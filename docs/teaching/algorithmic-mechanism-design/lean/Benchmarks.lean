/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.MechanismDesign.RandomSamplingOptimalPrice
import CSLibExt.Algorithms.Lean.Query.DemandQueryLowerBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Weeks 13–14: name the adversary; the RSOP frontier

Checked solutions for week 13 (benchmarks and the demand-query lower bound) and for the
two-bid frontier exercise of week 14. The general fourfold bound for RSOP is an open
statement (`RandomSampling.FourfoldBound`); nothing here assumes it.
-/

namespace AlgorithmicMechanismDesign.Benchmarks

open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.DigitalGoods

/-! ## Week 13. Prior-free versus prior-independent -/

theorem winners_944 (p : ℝ) : (winners ![(9 : ℝ), 4, 4] p : ℝ) =
    (if p ≤ 9 then 1 else 0) + (if p ≤ 4 then 1 else 0) + (if p ≤ 4 then 1 else 0) := by
  rw [winners_eq_sum, Fin.sum_univ_three]
  rfl

theorem two_le_winners_944 (p : ℝ) : 2 ≤ winners ![(9 : ℝ), 4, 4] p ↔ p ≤ 4 := by
  rw [← Nat.cast_le (α := ℝ), winners_944]
  by_cases h4 : p ≤ 4
  · have h9 : p ≤ 9 := by linarith
    norm_num [h4, h9]
  · by_cases h9 : p ≤ 9 <;> norm_num [h4, h9]

/-- **Exercise 13.1 (compute).** For bids `(9, 4, 4)`, `F⁽²⁾ = 12` (three copies at `4`), not
the welfare `17`; the price `9` sells one copy and does not count. -/
theorem ex13_1_F2 : F2 ![(9 : ℝ), 4, 4] = 12 ∧ welfare ![(9 : ℝ), 4, 4] = 17 ∧
    ¬ 2 ≤ winners ![(9 : ℝ), 4, 4] 9 := by
  refine ⟨?_, by rw [welfare, Fin.sum_univ_three]; norm_num,
    fun h ↦ absurd ((two_le_winners_944 _).mp h) (by norm_num)⟩
  apply benchmark_eq_of (by norm_num)
  · intro i hi
    fin_cases i
    · exact absurd ((two_le_winners_944 _).mp hi) (by norm_num)
    all_goals
      change priceRevenue _ 4 ≤ 12
      rw [priceRevenue, winners_944]
      norm_num
  · right
    refine ⟨1, (two_le_winners_944 _).mpr (by norm_num), ?_⟩
    change priceRevenue _ 4 = 12
    rw [priceRevenue, winners_944]
    norm_num

/-- **Exercise 13.2 (prove).** The transfer: a prior-free approximation of the normalized
benchmark `F` is prior-independent for every family of finite priors. -/
theorem ex13_2_transfer {β : ℝ} {R : (Fin 3 → ℝ) → ℝ} (h : IsPriorFreeApprox β optimalPriceRevenue R)
    (𝓕 : Set (FinitePrior (Fin 3 → ℝ))) :
    IsPriorIndependentApprox β R postedPrices 𝓕 :=
  h.isPriorIndependentApprox (benchmark_one_isNormalized 𝓕)

open Cslib Cslib.Query.BundleQuery in
/-- If each algorithm returns exact demand for every normalized monotone valuation when items
cost `2`, the six-good run on `baseVal` queries at least `19` distinct bundles, and the
four-good run on `baseVal` queries at least `5`. -/
theorem ex13_2_queries
    (A : FreeM (ValueQuery (2 * 3) ℚ) (Bundle (2 * 3))) (hA : CorrectOn A twoPrices)
    (B : FreeM (ValueQuery (2 * 2) ℚ) (Bundle (2 * 2))) (hB : CorrectOn B twoPrices) :
    19 ≤ (queries baseVal A).toFinset.card ∧ 5 ≤ (queries baseVal B).toFinset.card :=
  ⟨le_of_eq_of_le (by decide) (choose_sub_one_le_card_queries (by norm_num) hA),
    five_le_card_queries_four hB⟩

/-- **Exercise 13.3 (refute).** `F⁽²⁾` is not normalized for single prices, and a rule that is
optimal for a prior concentrated on `(1, 1)` is no prior-free approximation of `F⁽²⁾`. -/
theorem ex13_3_converse_fails :
    ¬ IsNormalized F2 (postedPrices (ι := Fin 2)) {FinitePrior.pure ![10, 0]} ∧
    IsPriorIndependentApprox 1 (fun b : Fin 2 → ℝ => priceRevenue b 1) postedPrices
      {FinitePrior.pure ![1, 1]} ∧
    ∀ β, ¬ IsPriorFreeApprox β F2 (fun b : Fin 2 → ℝ => priceRevenue b 1) :=
  ⟨benchmark_two_not_isNormalized, priceRevenue_one_isPriorIndependentApprox_point_mass,
    not_isPriorFreeApprox_priceRevenue_one⟩

/-! ## Week 14. The RSOP frontier, two bids -/

open RandomSampling

/-- **Frontier exercise (compute).** For `(10, 3)` the splits earn `3` and the unsplit outcomes
nothing: `E[RSOP] = 3/2`, a quarter of `F⁽²⁾ = 6`. -/
theorem ex14_frontier_distinct :
    expectedRevenue ![(10 : ℝ), 3] = 3 / 2 ∧ 4 * expectedRevenue ![(10 : ℝ), 3] = F2 ![(10 : ℝ), 3] :=
  expectedRevenue_of_lt (by norm_num) (by norm_num)

/-- Equal bids sell in both splits: `E[RSOP] = 4`, half of `F⁽²⁾ = 8`. -/
theorem ex14_frontier_equal :
    expectedRevenue ![(4 : ℝ), 4] = 4 ∧ F2 ![(4 : ℝ), 4] = 2 * expectedRevenue ![(4 : ℝ), 4] :=
  expectedRevenue_of_eq (by norm_num)

/-- For two nonnegative bids the fourfold inequality holds; the unrestricted market-size
conjecture on nonnegative bids remains open. -/
theorem ex14_frontier_small (b : Fin 2 → ℝ) (hb : ∀ i, 0 ≤ b i) : F2 b ≤ 4 * expectedRevenue b :=
  fourfold_of_card_le_two le_rfl b hb

/-- The signed extension is not the conjecture: at `(-1, -1)` expected receipts are `-1`,
whereas the benchmark can always earn zero by not selling. -/
example : expectedRevenue ![(-1 : ℝ), -1] = -1 ∧
    ¬ F2 ![(-1 : ℝ), -1] ≤ 4 * expectedRevenue ![(-1 : ℝ), -1] := by
  have h : expectedRevenue ![(-1 : ℝ), -1] = -1 := by
    rw [expectedRevenue_fin_two]
    norm_num
  refine ⟨h, ?_⟩
  rw [h]
  have h₀ : 0 ≤ F2 ![(-1 : ℝ), -1] := zero_le_benchmark 2 _
  linarith

end AlgorithmicMechanismDesign.Benchmarks
