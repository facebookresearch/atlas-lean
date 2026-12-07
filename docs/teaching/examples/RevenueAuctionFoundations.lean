/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
import MathlibExt.GameTheory.MechanismDesign.AllocationLottery
import MathlibExt.GameTheory.MechanismDesign.FiniteMenuChoice
import MathlibExt.GameTheory.MechanismDesign.TwoGoodPrices
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Auction labs: laws, allocations, posted prices and menus (weeks 1–4) -/

namespace AuctionCourse.Foundations

open MathlibExt.GameTheory.MechanismDesign
open scoped BigOperators
noncomputable section

section Laws

-- The Boolean coordinates record whether each item has value 3 in the opening prior.
private def highLaw (x y : Bool) : ℝ :=
  if x = y then 1 / 2 else 0

private def secondLaw (_ : Bool × Bool) : ℝ := 1 / 4

/-- 1A. The high first buyer and two positive second-buyer coordinates. -/
theorem w01_calculation : highLaw true true * secondLaw (true, true) = 1 / 8 := by
  norm_num [highLaw, secondLaw]

/-- 1B. Take the marginal over the four types of the independent second buyer. -/
theorem w01_derivation (x y : Bool) :
    (∑ s : Bool × Bool, highLaw x y * secondLaw s) = highLaw x y := by
  cases x <;> cases y <;> norm_num [Fintype.sum_prod_type, Fintype.sum_bool, highLaw, secondLaw]

/-- 1C. The two item indicators of the first buyer do not factor. -/
theorem w01_counterexample : highLaw true true = 1 / 2 ∧
    (∑ y, highLaw true y) * (∑ x, highLaw x true) = 1 / 4 := by
  norm_num [Fintype.sum_bool, highLaw]

end Laws

section Lotteries

/-- 2A. A point mass giving just the first good to the buyer is worth 2. -/
theorem w02_calculation :
    AllocationLottery.expectedValue
      (.single (fun g : Bool ↦ if g then none else some ())) ()
      (BundleValuation.ofAdditive (fun g : Bool ↦ if g then 3 else 2) (by
        intro g
        cases g <;> norm_num))
      = 2 := by
  rw [AllocationLottery.expectedValue_ofAdditive]
  norm_num [Fintype.sum_bool]

/-- 2B. The additive formula and the capacity bound use the same joint lottery. -/
theorem w02_derivation {G I : Type*} [Fintype G] [Fintype I] [DecidableEq I]
    (L : AllocationLottery G I) (i : I) (v : G → ℝ) (hv : ∀ g, 0 ≤ v g) :
    L.expectedValue i (BundleValuation.ofAdditive v hv) = ∑ g, L.marginal i g * v g ∧
      ∀ g, (∑ k, L.marginal k g) ≤ 1 :=
  ⟨L.expectedValue_ofAdditive i v hv, L.sum_marginal_le_one⟩

/-- 2C. A pair-only valuation distinguishes two laws with identical marginals. -/
theorem w02_counterexample :
    ∃ (v : BundleValuation Bool) (L M : AllocationLottery Bool Unit),
      (∀ S, v.value S = if false ∈ S ∧ true ∈ S then 1 else 0) ∧
      (∀ g, L.marginal () g = 1 / 2 ∧ M.marginal () g = 1 / 2) ∧
      L.expectedValue () v = 1 / 2 ∧ M.expectedValue () v = 0 :=
  AllocationLottery.exists_same_marginals_different_expectedValue

end Lotteries

section Prices

open TwoGoodPrices FiniteMonopolyRevenue

private def uniform (_ _ : Bool) : ℝ := 1 / 4
private def binary (a : ℝ) (i : Bool) : ℝ := if i then a + 1 else a

/-- 3A. At price 2, the fair `{1,2}` buyer pays expected 1, not 0. -/
theorem w03_calculation :
    postedRevenue (binary 1) (fun _ ↦ 1 / 2) 2 = 1 ∧
    expectedPayment (fun _ : Bool ↦ 1 / 2) (fun i ↦ if 2 < binary 1 i then 2 else 0) = 0 := by
  norm_num [postedRevenue, tailMass, expectedPayment, Fintype.sum_bool, binary]

private theorem separate_binary {a : ℝ} (h : a = 0 ∨ a = 1) :
    IsGreatest (separateRevenues uniform (binary a) (binary a)) (a + 1) := by
  rcases h with rfl | rfl <;> constructor
  · exact ⟨1, 1, by norm_num, by norm_num,
      by norm_num [separate, Fintype.sum_bool, uniform, binary, postedPayment]⟩
  · rintro _ ⟨p, q, _, _, rfl⟩
    norm_num [separate, Fintype.sum_bool, uniform, binary, postedPayment]
    split_ifs <;> linarith
  · exact ⟨2, 2, by norm_num, by norm_num,
      by norm_num [separate, Fintype.sum_bool, uniform, binary, postedPayment]⟩
  · rintro _ ⟨p, q, _, _, rfl⟩
    norm_num [separate, Fintype.sum_bool, uniform, binary, postedPayment]
    split_ifs <;> linarith

private theorem bundle_high : IsGreatest (bundleRevenues uniform (binary 1) (binary 1)) (9 / 4) := by
  constructor
  · exact ⟨3, by norm_num, by norm_num [bundled, Fintype.sum_bool, uniform, binary, postedPayment]⟩
  · rintro _ ⟨p, _, rfl⟩
    norm_num [bundled, Fintype.sum_bool, uniform, binary, postedPayment]
    split_ifs <;> linarith

/-- 3B. For fair `{1,2}` coordinates, maximize over all prices, not just two witnesses. -/
theorem w03_derivation :
    IsGreatest (separateRevenues uniform (binary 1) (binary 1)) 2 ∧
    IsGreatest (bundleRevenues uniform (binary 1) (binary 1)) (9 / 4) := by
  have hs := separate_binary (a := 1) (Or.inr rfl)
  norm_num at hs
  exact ⟨hs, bundle_high⟩

/-- 3C. For fair `{0,1}` coordinates, separate sale instead wins. -/
theorem w03_counterexample :
    IsGreatest (separateRevenues uniform (binary 0) (binary 0)) 1 ∧
    IsGreatest (bundleRevenues uniform (binary 0) (binary 0)) (3 / 4) := by
  refine ⟨by simpa using separate_binary (a := 0) (Or.inl rfl), ?_⟩
  constructor
  · exact ⟨1, by norm_num, by norm_num [bundled, Fintype.sum_bool, uniform, binary, postedPayment]⟩
  · rintro _ ⟨p, _, rfl⟩
    norm_num [bundled, Fintype.sum_bool, uniform, binary, postedPayment]
    split_ifs <;> linarith

end Prices

section Menus

open FiniteMenu

private def service (e : Fin 3) : ℝ := if e = 0 then 0 else if e = 1 then 1 / 2 else 1
private def fee (e : Fin 3) : ℝ := if e = 0 then 0 else if e = 1 then 1 else 3
private def net (v : ℝ) (e : Fin 3) : ℝ := v * service e - fee e

/-- 4A. Compare a strict utility win with a payment tie-break. -/
theorem w04_calculation : select Finset.univ Finset.univ_nonempty (net 3) fee = 1 ∧
    select Finset.univ Finset.univ_nonempty (net 4) fee = 2 := by
  constructor <;> rw [select_eq_iff] <;> refine ⟨Finset.mem_univ _, fun j _ ↦ ?_⟩ <;>
    fin_cases j <;> norm_num [score, Prod.Lex.toLex_le_toLex, net, service, fee]

/-- 4B. Convert the menu into a DSIC direct rule and check opt-out at every report. -/
theorem w04_derivation :
    let M := direct Finset.univ Finset.univ_nonempty service fee (fun v q : ℝ ↦ v * q)
    IsDominantStrategyIncentiveCompatible
        (Taxation.quasilinearUtility (fun _ : Unit ↦ (· * ·) : Unit → ℝ → ℝ → ℝ)) M ∧
      ∀ θ : Unit → ℝ, 0 ≤ θ () * (M θ).1 - (M θ).2 () := by
  dsimp only
  refine ⟨direct_isDominantStrategyIncentiveCompatible _ _ _ _ _, fun θ ↦ ?_⟩
  exact direct_utility_nonneg _ _ service fee (fun v q : ℝ ↦ v * q) θ
    (out := 0) (Finset.mem_univ _) (by simp [service, fee])

/-- 4C. Choosing by label before payment changes revenue even at zero surplus. -/
theorem w04_counterexample :
    let pay : Fin 2 → ℝ := fun j ↦ if j = 0 then 2 else 0
    select Finset.univ Finset.univ_nonempty (fun _ ↦ 0) pay = 0 ∧
    select Finset.univ Finset.univ_nonempty (fun _ ↦ 0) (fun _ : Fin 2 ↦ 0) = 1 ∧
    pay 1 < pay 0 := by
  dsimp only
  refine ⟨?_, ?_, by norm_num⟩ <;> rw [select_eq_iff] <;>
    refine ⟨Finset.mem_univ _, fun j _ ↦ ?_⟩ <;>
    fin_cases j <;> norm_num [score, Prod.Lex.toLex_le_toLex]

end Menus

#print axioms w01_calculation
#print axioms w01_derivation
#print axioms w01_counterexample
#print axioms w02_calculation
#print axioms w02_derivation
#print axioms w02_counterexample
#print axioms w03_calculation
#print axioms w03_derivation
#print axioms w03_counterexample
#print axioms w04_calculation
#print axioms w04_derivation
#print axioms w04_counterexample

end
end AuctionCourse.Foundations
