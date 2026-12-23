import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod

open scoped BigOperators

def validOutcomeDistribution {Ω : Type} [Fintype Ω] (p : Ω → ℝ) : Prop :=
  (∀ s, 0 ≤ p s) ∧ (∑ s, p s) = 1

def perfectlyPredictable {Ω : Type} (p : Ω → ℝ) : Prop :=
  ∀ s, p s = 0 ∨ p s = 1

def wishpool_target_prop : Prop :=
  ∀ (P : Bool × Bool × Bool → ℝ) (p13 p23 : Bool × Bool → ℝ)
    (p1 p3 : Bool → ℝ),
    validOutcomeDistribution P → validOutcomeDistribution p13 →
    perfectlyPredictable P →
    (∀ a, (∑ b : Bool, ∑ c : Bool, P (a,b,c))=p1 a) →
    (∀ a, (∑ c : Bool, p13 (a,c))=p1 a) →
    (∀ c, (∑ b : Bool, p23 (b,c))=p3 c) →
    (∀ b c, (∑ a : Bool, P (a,b,c))=p23 (b,c)) →
    (∀ c, (∑ a : Bool, p13 (a,c))=p3 c) →
    ∀ a c, (∑ b : Bool, P (a,b,c))=p13 (a,c)
