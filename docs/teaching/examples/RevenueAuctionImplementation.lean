/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import MathlibExt.GameTheory.MechanismDesign.CyclicImplementability
import MathlibExt.GameTheory.MechanismDesign.FiniteMonopolyRevenue
import MathlibExt.GameTheory.MechanismDesign.FiniteRevenueProgram
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Auction labs: cycles, scalar optimum and finite LP (weeks 5–7) -/

namespace AuctionCourse.Implementation

open MathlibExt.GameTheory.MechanismDesign
open scoped BigOperators
noncomputable section

section Cycles

open SocialChoiceMonotonicity Taxation

-- Rows are true types; columns are alternatives in the same order.
private def cycleValues : Fin 3 → Fin 3 → ℝ := ![![2, 0, 3], ![3, 2, 0], ![0, 3, 2]]

/-- 5A. Subtract swapped values from truthful values for every distinct pair. -/
theorem w05_calculation (a b : Fin 3) (h : a ≠ b) :
    cycleValues a a - cycleValues a b + (cycleValues b b - cycleValues b a) = 1 := by
  fin_cases a <;> fin_cases b <;> simp_all [cycleValues] <;> norm_num

/-- 5B. The potential construction supplies implementing transfers for a cyclic rule. -/
theorem w05_derivation {I O : Type*} [DecidableEq I] {V : I → Set (O → ℝ)}
    (f : (∀ i, V i) → O) (h : IsCyclicallyMonotone f) :
    ∃ p : (∀ i, V i) → I → ℝ,
      IsDominantStrategyIncentiveCompatible (quasilinearUtility (fun _ r ↦ r.val))
        (fun b ↦ (f b, p b)) :=
  (isCyclicallyMonotone_iff_exists_dsic (f := f)).mp h

/-- 5C. All pair comparisons pass, but three deviations cancel the transfers and contradict IC. -/
theorem w05_counterexample :
    (∀ a b, cycleValues a b + cycleValues b a ≤ cycleValues a a + cycleValues b b) ∧
      ¬ ∃ p : Fin 3 → ℝ,
        ∀ a b, cycleValues a b - p b ≤ cycleValues a a - p a := by
  constructor
  · intro a b
    by_cases h : a = b
    · subst b
      exact le_rfl
    · linarith [w05_calculation a b h]
  · rintro ⟨p, h⟩
    have h₁ := h 1 0
    have h₂ := h 2 1
    have h₀ := h 0 2
    norm_num [cycleValues] at h₁ h₂ h₀
    linarith

end Cycles

section Scalar

open FiniteMonopolyRevenue

private def scalarValues : Fin 3 → ℝ := ![0, 2, 3]
private def scalarMass : Fin 3 → ℝ := ![1 / 4, 1 / 4, 1 / 2]

/-- 6A. The attained maximum is tied at 2 and 3. -/
theorem w06_calculation : postedRevenue scalarValues scalarMass 2 = 3 / 2 ∧
    postedRevenue scalarValues scalarMass 3 = 3 / 2 := by
  norm_num [postedRevenue, tailMass, Fin.sum_univ_succ, scalarValues, scalarMass]

/-- 6B. Check the bound for every truthful and individually rational scalar rule. -/
theorem w06_derivation (q p : Fin 3 → ℝ) (hq : ∀ i, q i ∈ Set.Icc 0 1)
    (hic : ∀ i j, scalarValues i * q j - p j ≤ scalarValues i * q i - p i)
    (hir : ∀ i, 0 ≤ scalarValues i * q i - p i) : expectedPayment scalarMass p ≤ 3 / 2 := by
  have hv : StrictMono scalarValues := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [scalarValues] at *
  have hm : ∀ i, 0 ≤ scalarMass i := by
    intro i
    fin_cases i <;> norm_num [scalarMass]
  apply expectedPayment_le_of_postedRevenue_le hv hq hic hir hm
  intro price hprice
  refine postedRevenue_le_of_candidates (v := scalarValues) hm (by norm_num) (fun i _ ↦ ?_) hprice
  fin_cases i <;> norm_num [postedRevenue, tailMass, Fin.sum_univ_succ, scalarValues, scalarMass]

/-- 6C. A fee of 2 with no service preserves IC but violates IR and exceeds the bound. -/
theorem w06_counterexample :
    (∀ i : Fin 3, scalarValues i * 0 - (2 : ℝ) ≤ scalarValues i * 0 - 2) ∧
      (∀ i, ¬ 0 ≤ scalarValues i * 0 - (2 : ℝ)) ∧
      3 / 2 < expectedPayment scalarMass (fun _ ↦ 2) := by
  norm_num [expectedPayment, scalarMass, Fin.sum_univ_succ]

end Scalar

section Program

open FiniteRevenueProgram

private abbrev RaffleType (_ : Unit) := Unit
private def raffle : Point RaffleType Bool := fun (_, c) ↦
  match c with
  | .inl _ => 1 / 2
  | .inr _ => 1
private def raffleValue : ∀ i : Unit, RaffleType i → Bool → ℝ := fun _ _ a ↦ if a then 2 else 0

private theorem raffleSimplex : SimplexFeasible raffle := by
  intro b
  constructor
  · intro a
    norm_num [probability, raffle]
  · norm_num [massRow, LinearMap.sum_apply, Fintype.sum_bool, probability, raffle]

/-- 7A. A half chance at a value of 2, with a payment of 1, gives zero truthful surplus. -/
theorem w07_calculation : utilityRow raffleValue () () (fun _ ↦ ()) raffle = 0 := by
  norm_num [utilityRow_apply, Fintype.sum_bool, raffleValue, probability, payment, raffle]

/-- 7B. Turn rows into a sampler, recover the rows, and retain the objective. -/
theorem w07_derivation :
    let m := toMechanism raffle raffleSimplex
    (m (fun _ ↦ ())).1.weights true = 1 / 2 ∧
      ofMechanism m = raffle ∧ expectedRevenue (fun _ ↦ 1) m = 1 := by
  dsimp only
  refine ⟨by norm_num [probability, raffle], ofMechanism_toMechanism _ _, ?_⟩
  rw [expectedRevenue_toMechanism]
  norm_num [revenueRow, LinearMap.sum_apply, smul_eq_mul, payment, raffle]

/-- 7C. A feasible lottery cannot promise an indivisible item to each of two bidders for sure. -/
theorem w07_counterexample : ¬ ∃ (m : Mechanism (fun _ : Fin 2 ↦ Unit) (Option (Fin 2))),
    ∀ i : Fin 2, (m (fun _ ↦ ())).1.weights (some i) = 1 := by
  rintro ⟨m, h⟩
  let q := (m (fun _ ↦ ())).1
  have ht := q.total_of_fintype
  rw [Fintype.sum_option, Fin.sum_univ_two, h 0, h 1] at ht
  linarith [q.weights_nonneg none]

end Program

#print axioms w05_calculation
#print axioms w05_derivation
#print axioms w05_counterexample
#print axioms w06_calculation
#print axioms w06_derivation
#print axioms w06_counterexample
#print axioms w07_calculation
#print axioms w07_derivation
#print axioms w07_counterexample

end
end AuctionCourse.Implementation
