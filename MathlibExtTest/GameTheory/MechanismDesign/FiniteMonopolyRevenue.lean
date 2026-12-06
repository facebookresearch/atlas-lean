/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.FiniteMonopolyRevenue
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Reflection
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.GameTheory.MechanismDesign.FiniteMonopolyRevenue

open MathlibExt.GameTheory.MechanismDesign.FiniteMonopolyRevenue
open scoped BigOperators

private noncomputable def v : Fin 3 → ℝ := ![1, 2, 5]
private noncomputable def mass : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]

private theorem v_strictMono : StrictMono v := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [v] at *

private theorem mass_nonneg (i : Fin 3) : 0 ≤ mass i := by
  fin_cases i <;> norm_num [mass]

example : ∑ i, mass i = 1 := by norm_num [mass, Fin.sum_univ_succ]

-- All three candidate revenues are distinct. The middle price beats the top and bottom prices.
example : postedRevenue v mass 1 = 1 ∧ postedRevenue v mass 2 = 3 / 2 ∧
    postedRevenue v mass 5 = 5 / 4 := by
  norm_num [postedRevenue, tailMass, v, mass, Fin.sum_univ_succ]

private theorem posted_bound (p : ℝ) (hp : 0 ≤ p) : postedRevenue v mass p ≤ 3 / 2 := by
  refine postedRevenue_le_of_candidates mass_nonneg (by norm_num) (fun i _ => ?_) hp
  fin_cases i <;> norm_num [postedRevenue, tailMass, v, mass, Fin.sum_univ_succ]

-- The optimal posted mechanism attains the bound over all nonnegative prices and DSIC/IR lotteries.
example : ∃ p, (∀ i, postedAllocation p (v i) ∈ Set.Icc 0 1) ∧
    (∀ i j, v i * postedAllocation p (v j) - postedPayment p (v j) ≤
      v i * postedAllocation p (v i) - postedPayment p (v i)) ∧
    (∀ i, 0 ≤ v i * postedAllocation p (v i) - postedPayment p (v i)) ∧
    expectedPayment mass (fun i => postedPayment p (v i)) = 3 / 2 ∧
    ∀ (q payment : Fin 3 → ℝ), (∀ i, q i ∈ Set.Icc 0 1) →
      (∀ i j, v i * q j - payment j ≤ v i * q i - payment i) →
      (∀ i, 0 ≤ v i * q i - payment i) → expectedPayment mass payment ≤ 3 / 2 := by
  obtain ⟨p, hp, _, hmax, hq, hIC, hIR, hopt⟩ := exists_optimal_postedMechanism v v_strictMono
    mass_nonneg
  have hr : expectedPayment mass (fun i => postedPayment p (v i)) = 3 / 2 := by
    rw [expectedPayment_postedPayment]
    refine le_antisymm (posted_bound p hp) ?_
    have htwo := hmax 2 (by norm_num)
    norm_num [postedRevenue, tailMass, v, mass, Fin.sum_univ_succ] at htwo ⊢
    exact htwo
  exact ⟨p, hq, hIC, hIR, hr, fun q P hf hi hj => hr ▸ hopt q P hf hi hj⟩

-- A genuinely fractional feasible mechanism, with a subsidy at the lowest report.
private noncomputable def alloc : Fin 3 → ℝ := ![1 / 4, 1 / 2, 3 / 4]
private noncomputable def transfer : Fin 3 → ℝ := ![-1 / 4, 1 / 4, 3 / 2]

example : transfer 0 < 0 ∧ expectedPayment mass transfer = 7 / 16 ∧
    expectedPayment mass transfer ≤ postedRevenue v mass 2 := by
  refine ⟨by norm_num [transfer], by norm_num [expectedPayment, mass, transfer, Fin.sum_univ_succ],
    ?_⟩
  apply expectedPayment_le_of_postedRevenue_le v_strictMono (q := alloc)
  · intro i
    fin_cases i <;> norm_num [Set.mem_Icc, alloc]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [v, alloc, transfer]
  · intro i
    fin_cases i <;> norm_num [v, alloc, transfer]
  · exact mass_nonneg
  · intro p hp
    have he : postedRevenue v mass 2 = 3 / 2 := by
      norm_num [postedRevenue, tailMass, v, mass, Fin.sum_univ_succ]
    rw [he]
    exact posted_bound p hp

-- At equality the buyer has zero surplus, yet trading rather than declining matters for revenue.
example : postedAllocation 2 (v 1) = 1 ∧ postedPayment 2 (v 1) = 2 ∧
    v 1 * postedAllocation 2 (v 1) - postedPayment 2 (v 1) = 0 ∧
    expectedPayment mass (fun i => if (2 : ℝ) < v i then 2 else 0) = 1 / 2 ∧
    1 / 2 < postedRevenue v mass 2 := by
  norm_num [postedAllocation, postedPayment, postedRevenue, tailMass, expectedPayment,
    Fin.sum_univ_succ, v, mass]

-- Declining at a utility tie is also truthful and IR. It is not revenue equivalent.
example :
    let q : Fin 3 → ℝ := fun i => if (2 : ℝ) < v i then 1 else 0
    let payment : Fin 3 → ℝ := fun i => if (2 : ℝ) < v i then 2 else 0
    (∀ i j, v i * q j - payment j ≤ v i * q i - payment i) ∧
      (∀ i, 0 ≤ v i * q i - payment i) ∧ expectedPayment mass payment = 1 / 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [v]
  · intro i
    fin_cases i <;> norm_num [v]
  · norm_num [expectedPayment, v, mass, Fin.sum_univ_succ]

-- The same deterministic cutoff can be implemented at lower prices with a loser subsidy.
example :
    let payment : Fin 3 → ℝ := ![-1 / 2, 3 / 2, 3 / 2]
    ∀ i, payment i ≤ postedPayment (v 1) (v i) := by
  dsimp only
  apply payment_le_postedPayment_of_threshold (q := ![0, 1, 1]) (1 : Fin 3)
  · intro i
    fin_cases i <;> norm_num [v, postedAllocation]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [v]
  · intro i
    fin_cases i <;> norm_num [v]

-- Dropping IR allows a report-independent fee above the optimal posted revenue.
example :
    let q : Fin 3 → ℝ := fun _ => 0
    let payment : Fin 3 → ℝ := fun _ => 2
    (∀ i, q i ∈ Set.Icc 0 1) ∧ (∀ i j, v i * q j - payment j ≤ v i * q i - payment i) ∧
      (∀ i, ¬ 0 ≤ v i * q i - payment i) ∧
      postedRevenue v mass 2 < expectedPayment mass payment := by
  norm_num [Set.mem_Icc, postedRevenue, tailMass, expectedPayment, Fin.sum_univ_succ, v, mass]

-- The all-zero law has a zero optimum, even if the buyer trades at the zero price.
example : postedAllocation 0 0 = 1 ∧ postedRevenue (fun _ => 0) mass 0 = 0 ∧
    ∀ p, 0 ≤ p → postedRevenue (fun _ => 0) mass p ≤ 0 := by
  refine ⟨by simp [postedAllocation], postedRevenue_zero _ _, fun p hp => ?_⟩
  exact postedRevenue_le_of_candidates mass_nonneg (le_refl 0) (fun _ _ => by simp) hp

-- The false bidder faces the true bidder's fixed bid as a price; the true bidder does not trade.
private noncomputable def profileAllocation (i : Bool) (reports : Bool → ℝ) : ℝ :=
  if i then 0 else postedAllocation (reports true) (reports false)

private noncomputable def profilePayment (i : Bool) (reports : Bool → ℝ) : ℝ :=
  if i then 0 else postedPayment (reports true) (reports false)

private theorem profile_DSIC :
    MathlibExt.GameTheory.MechanismDesign.IsDominantStrategyIncentiveCompatible
      (Θ := fun _ : Bool => ℝ)
      (fun i t o => t * profileAllocation i o - profilePayment i o) id := by
  intro i θ r
  cases i
  · simpa [profileAllocation, profilePayment] using postedPrice_incentiveCompatible (θ true)
      (θ false) r
  · simp [profileAllocation, profilePayment]

example (t r : ℝ) : t * postedAllocation 2 r - postedPayment 2 r ≤
    t * postedAllocation 2 t - postedPayment 2 t := by
  simpa [profileAllocation, profilePayment] using
    fixedRivals_incentiveCompatible (v := fun _ t => t) profile_DSIC false (fun _ => 2) t r

end MathlibExtTest.GameTheory.MechanismDesign.FiniteMonopolyRevenue
