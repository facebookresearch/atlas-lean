/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.FounderMutationSFSComplete
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tests for the founder-mutation limit theorems

Positive concrete tests for both `tendsto_typeOneSize` and `lintegral_founderCount`, plus a
negative boundary test showing `lintegral_founderCount` fails when the hypothesis $0 < f$ is
dropped ($f = 0$).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology ENNReal BoundedContinuousFunction
open Domains.Biology.CancerGenomics.FounderMutationSFS
open WantedExt.Biology.CancerGenomics.FounderMutationSFSWanted

namespace DomainsTest.Biology.CancerGenomics.FounderMutationSFSComplete

/-- Positive concrete test for `lintegral_founderCount`: at $\alpha = 1/2$, $C = 1$, $f = 1/2$,
the expected founder count equals $2 / \pi > 0$. -/
theorem lintegral_founderCount_half_half :
    ∫⁻ e, (founderCount 1 (1 / 2) (1 / 2) e : ℝ≥0∞) ∂arrivalLaw = ENNReal.ofReal (2 / π) := by
  rw [lintegral_founderCount (by norm_num) (by norm_num) one_pos (by norm_num) (by norm_num),
    founderSFS_half]
  norm_num

example : ENNReal.ofReal (2 / π) ≠ 0 :=
  (ENNReal.ofReal_pos.2 (div_pos two_pos pi_pos)).ne'

/-- Positive concrete test for `lintegral_founderCount` with non-unit scale $C = 3$ and
$f = 1/5$, giving $4 / \pi$. -/
theorem lintegral_founderCount_scale_three :
    ∫⁻ e, (founderCount 3 (1 / 2) (1 / 5) e : ℝ≥0∞) ∂arrivalLaw = ENNReal.ofReal (4 / π) := by
  rw [lintegral_founderCount (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    founderSFS_half]
  congr 1
  have h4 : (1 / (1 / 5 : ℝ) - 1) ^ (1 / 2 : ℝ) = 2 := by
    rw [show (1 / (1 / 5 : ℝ) - 1 : ℝ) = 2 ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h4]
  ring

/-- Nontrivial bounded continuous test function $g(x) = (1 + x^2)^{-1}$. -/
noncomputable def invOneAddSq : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x : ℝ => (1 + x ^ 2)⁻¹, by fun_prop (disch := intro x; positivity)⟩ 1 (fun x y => by
      change |(1 + x ^ 2)⁻¹ - (1 + y ^ 2)⁻¹| ≤ 1
      have hx0 : 0 < (1 + x ^ 2)⁻¹ := by positivity
      have hy0 : 0 < (1 + y ^ 2)⁻¹ := by positivity
      have hx1 : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
      have hy1 : (1 + y ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg y])
      rw [abs_le]; constructor <;> linarith)

/-- Positive concrete test for `tendsto_typeOneSize`: at $\lambda_0 = 1/2$, $\lambda_1 = 1$,
$u_1 = 1$, $V_0 = 1$ with $g(x) = (1 + x^2)^{-1}$. -/
theorem tendsto_typeOneSize_half_one :
    Tendsto (fun t => ∫ p, invOneAddSq (exp (-(1 * (t - medianSuccessTime (1 / 2) 1 1))) *
        typeOneSize (1 / 2) 1 1 1 t p) ∂twoTypeLaw) atTop
      (𝓝 (∫ e, invOneAddSq (founderSum (founderTailConst (1 / 2) 1 * 1)
        ((1 / 2) / 1) e) ∂arrivalLaw)) :=
  tendsto_typeOneSize (by norm_num) (by norm_num) le_rfl one_pos one_pos invOneAddSq

/-- Negative boundary test for `lintegral_founderCount`: dropping only $0 < f$ (taking $f = 0$
while $0 < \alpha < 1$, $0 < C$, and $f < 1$ all hold) breaks the identity because every point has
nonnegative frequency, giving $\top \neq \mathrm{ofReal}(\mathrm{founderSFS}(1/2, 0))$. -/
theorem lintegral_founderCount_zero_ne :
    ∫⁻ e, (founderCount 1 (1 / 2) 0 e : ℝ≥0∞) ∂arrivalLaw ≠
      ENNReal.ofReal (founderSFS (1 / 2) 0) := by
  have htop : ∫⁻ e, (founderCount 1 (1 / 2) 0 e : ℝ≥0∞) ∂arrivalLaw = ⊤ := by
    have hae : ∀ᵐ e ∂arrivalLaw, (founderCount 1 (1 / 2) 0 e : ℝ≥0∞) = ⊤ := by
      have hae_pos : ∀ᵐ e ∂arrivalLaw, ∀ k : ℕ, 0 < e k := by
        have := isProbabilityMeasure_expMeasure (one_pos : (0 : ℝ) < 1)
        exact PoissonProcess.ae_interarrival_pos one_pos
          (fun i => ⟨(measurable_pi_apply i).aemeasurable, by
            unfold arrivalLaw
            simpa using Measure.infinitePi_map_eval (fun _ : ℕ => expMeasure (1 : ℝ)) i⟩)
      filter_upwards [hae_pos] with e hpos
      have huniv : {j : ℕ | (0 : ℝ) * founderSum 1 (1 / 2) e ≤
          founderPoint 1 (1 / 2) e j} = Set.univ := by
        ext j
        simp only [zero_mul, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        unfold founderPoint
        exact Real.rpow_nonneg
          (div_nonneg (Finset.sum_nonneg fun k _ => (hpos k).le) zero_le_one) _
      unfold founderCount
      rw [huniv, Set.encard_eq_top_iff.2 Set.infinite_univ]
      rfl
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  rw [htop]
  exact ENNReal.ofReal_ne_top.symm

end DomainsTest.Biology.CancerGenomics.FounderMutationSFSComplete
