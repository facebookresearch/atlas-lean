/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.ApproximateIdentityRealTendstoELpNormSubFejerMean

/-!
# A nonzero integrable instance of Fejér convergence

The theorem
`MathlibExtTest.Analysis.Fourier.ApproximateIdentityRealTendstoELpNormSubFejerMean.converges`
applies
`MathlibExt.Analysis.Fourier.ApproximateIdentityRealWanted.tendsto_eLpNorm_sub_fejerMean`
to a complex rectangular pulse with compact support and value `1 + Complex.I` on `[0, 1]`.

Source: D. Jerison, MIT 18.103 (Fall 2013), Fourier Integrals on $L^2(\mathbb{R})$ and
$L^1(\mathbb{R})$, §1, equation (1) and Theorem 3,
<https://math.mit.edu/~jerison/103/handouts/fourierint1.13.pdf>.
-/

open MeasureTheory Filter Topology Real

namespace MathlibExtTest.Analysis.Fourier.ApproximateIdentityRealTendstoELpNormSubFejerMean

public theorem converges :
    let f : ℝ → ℂ := (Set.Icc (0 : ℝ) 1).indicator (fun _ => 1 + Complex.I)
    Tendsto (fun N : ℝ => eLpNorm (fun x : ℝ => f x - (1 / (2 * π) : ℂ) *
        ∫ ξ in -N..N, ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
          (∫ y : ℝ, Complex.exp (-(y * ξ * Complex.I)) * f y) *
            Complex.exp (x * ξ * Complex.I))
        1 volume) atTop (𝓝 0) := by
  apply MathlibExt.Analysis.Fourier.ApproximateIdentityRealWanted.tendsto_eLpNorm_sub_fejerMean
  exact (integrable_indicator_iff measurableSet_Icc).2 (integrable_const _)

end MathlibExtTest.Analysis.Fourier.ApproximateIdentityRealTendstoELpNormSubFejerMean
