/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap.Canonical

/-! # Theorem 1 for the library benchmarks: client checks

End to end with the library objects only: the `ℝ≥0∞` benchmarks of `sequentialPostedPrice`
and of anonymous pricing, `IsRegular`, and `cStar`. -/

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.GameTheory.MechanismDesign
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
open MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap

-- The supremum statement for the library benchmarks.
example : IsLUB benchmarkRatios AnonymousPricingConstant.cStar := isLUB_benchmarkRatios

-- The constant is the one of the anonymous pricing constant module, by definition.
example : (cStar : ℝ) = AnonymousPricingConstant.cStar := rfl
example : (Q : ℝ → ℝ) = AnonymousPricingConstant.Q := rfl

-- Upper bound on a concrete family: one triangular law and the limiting triangular law
-- `TRI(∞)` (`equalRevenueLaw`).
example : sequentialPostedPriceBenchmark
      (fun i : Fin 2 => if i = 0 then triLaw 4 (1 / 4) else equalRevenueLaw) ≤
    ENNReal.ofReal AnonymousPricingConstant.cStar * anonymousPricingBenchmark
      (fun i : Fin 2 => if i = 0 then triLaw 4 (1 / 4) else equalRevenueLaw) := by
  have hprob : ∀ i : Fin 2, IsProbabilityMeasure
      ((fun i : Fin 2 => if i = 0 then triLaw 4 (1 / 4) else equalRevenueLaw) i) := by
    intro i; dsimp only; split_ifs <;> infer_instance
  have hreg : ∀ i : Fin 2,
      IsRegularLaw ((fun i : Fin 2 => if i = 0 then triLaw 4 (1 / 4) else equalRevenueLaw) i) := by
    intro i; dsimp only; split_ifs
    · exact isRegularLaw_triLaw (by norm_num) (by norm_num) (by norm_num)
    · exact isRegularLaw_equalRevenueLaw
  exact sequentialPostedPriceBenchmark_le_cStar_mul _ (fun i => (hreg i).nonneg)
    (fun i => (hreg i).concave)

-- The library sequential revenue at the identity order is the list formula.
example (μ : Fin 3 → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (p : Fin 3 → ℝ) :
    sequentialPostedPriceRevenue μ 1 p = seqRevenue μ (List.finRange 3) p := by
  rw [sequentialPostedPriceRevenue_eq_seqRevenue]; simp

-- For every `ε > 0` some family has anonymous benchmark exactly `1` and sequential benchmark
-- at least `cStar - ε`.
example : ∀ ε > 0, ∃ (n : ℕ) (μ : Fin n → Measure ℝ), (∀ i, IsProbabilityMeasure (μ i)) ∧
    (∀ i, μ i (Iio 0) = 0) ∧ (∀ i, IsRegular (μ i)) ∧ anonymousPricingBenchmark μ = 1 ∧
    ENNReal.ofReal (AnonymousPricingConstant.cStar - ε) ≤ sequentialPostedPriceBenchmark μ :=
  fun _ hε => exists_benchmark_family hε
