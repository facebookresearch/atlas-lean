/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.NormNum
import MathlibExt.Analysis.Fourier.ApproximateIdentityReal

open Filter MeasureTheory
open scoped Convolution Topology

open MathlibExt.Analysis.Fourier.ApproximateIdentityRealWanted

-- A signed kernel witnesses that the convergence theorem needs mass one, not positivity.
example {f : ℝ → ℂ} (hf : Integrable f) :
    let K : ℝ → ℝ := fun x =>
      2 * (Set.Icc (0 : ℝ) 1).indicator (fun _ => 1) x -
        (Set.Icc (1 : ℝ) 2).indicator (fun _ => 1) x
    Tendsto (fun ε : ℝ => eLpNorm
        (fun x => ((fun y => ε⁻¹ * K (y / ε)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x)
        1 volume) (𝓝[>] 0) (𝓝 0) := by
  intro K
  let k (a b : ℝ) := (Set.Icc a b).indicator (fun _ : ℝ => (1 : ℝ))
  have hk (a b : ℝ) : Integrable (k a b) :=
    (integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have hm (a b : ℝ) (hab : a ≤ b) : (∫ x, k a b x) = b - a := by
    simp only [k, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le hab]
  have hK : K = fun x => 2 * k 0 1 x - k 1 2 x := rfl
  apply tendsto_eLpNorm_convolution_rescale_sub (K := K) _ _ hf
  · rw [hK]
    exact ((hk 0 1).const_mul 2).sub (hk 1 2)
  · rw [hK, integral_sub ((hk 0 1).const_mul 2) (hk 1 2), integral_const_mul,
      hm 0 1 (by norm_num), hm 1 2 (by norm_num)]
    norm_num
