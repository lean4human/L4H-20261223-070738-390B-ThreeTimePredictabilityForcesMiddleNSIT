import Mathlib
import Target

open scoped BigOperators

def massAt {A : Type} [DecidableEq A] (a x : A) : ℝ := if x=a then 1 else 0

theorem perfectlyPredictable_point_mass {A : Type} [Fintype A] [DecidableEq A]
    (P : A → ℝ) (hp : validOutcomeDistribution P) (hc : perfectlyPredictable P) :
    ∃ a, ∀ x, P x=massAt a x := by
  have hex : ∃ a, P a=1 := by
    by_contra! hn
    have hz (x : A) : P x=0 := (hc x).resolve_right (hn x)
    have he := hp.2
    simp [hz] at he
  obtain ⟨a,ha⟩ := hex
  refine ⟨a,fun x => ?_⟩
  by_cases he : x=a
  · simp [he,massAt,ha]
  · rcases hc x with hx|hx
    · simp [he,massAt,hx]
    · have hsub : ({a,x} : Finset A) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun s _ _ => hp.1 s)
      rw [Finset.sum_pair (fun h => he h.symm),ha,hx,hp.2] at hle
      norm_num at hle

theorem wishpool_solution : wishpool_target_prop := by
  intro P p13 p23 p1 p3 hp h13 hc hfirst hrow hA hB hD
  obtain ⟨⟨a0,b0,c0⟩,hP⟩ := perfectlyPredictable_point_mass P hp hc
  have hfirst_zero (a : Bool) (ha : a≠a0) : p1 a=0 := by
    rw [← hfirst a]
    simp [hP,massAt,ha]
  have hlast_zero (c : Bool) (hz : c≠c0) : p3 c=0 := by
    rw [← hA c]
    simp [← hB,hP,massAt,hz]
  have hzero (a c : Bool) (hn : (a,c) ≠ (a0,c0)) : p13 (a,c)=0 := by
    by_cases ha : a=a0
    · have hz : c≠c0 := fun he => hn (Prod.ext ha he)
      have he := (hD c).trans (hlast_zero c hz)
      rw [Fintype.sum_bool] at he
      have h0 := h13.1 (false,c)
      have h1 := h13.1 (true,c)
      cases a <;> linarith
    · have he := (hrow a).trans (hfirst_zero a ha)
      rw [Fintype.sum_bool] at he
      have h0 := h13.1 (a,false)
      have h1 := h13.1 (a,true)
      cases c <;> linarith
  have hone : p13 (a0,c0)=1 := by
    have hsum := h13.2
    rwa [Finset.sum_eq_single (a0,c0) (fun v _ hv => by
      obtain ⟨a,c⟩ := v
      exact hzero a c hv) (fun h => (h (Finset.mem_univ _)).elim)] at hsum
  intro a c
  by_cases ha : a=a0
  · by_cases hz : c=c0
    · subst a
      subst c
      simp [hP,massAt,hone]
    · rw [hzero a c (fun he => hz (congrArg Prod.snd he))]
      simp [hP,massAt,hz]
  · rw [hzero a c (fun he => ha (congrArg Prod.fst he))]
    simp [hP,massAt,ha]
