/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import MathlibExt.Analysis.Fourier.ApproximateIdentityReal

/-!
# Approximate identities and Fejér means on `ℝ` in `L¹`

The real-line approximate-identity theorem (FourierAnalysis notes, Section 1, Theorem 4)
is proved in `MathlibExt.Analysis.Fourier.ApproximateIdentityReal` and re-exported here.
The convergence of Fejér means in `L¹` (Theorem 3) remains wanted.

The statements are written from the textbook text recorded for targets 13 and 15 in
`v1/Atlas/FourierAnalysis/targets.yaml` at commit `6191bf1ba03d204784385ef5be2472be88035b93`.
The archived formalizations (`CesaroSummation.cesaro_L1_convergence` and
`ApproxIdentityR.approxIdentity_tendsto_L1_norm`) rest on the sorried
`approxIdentity_tendsto_Lp_norm`. The archived formalization and its original
license/provenance remain in `v1/` (the original license text is `v1/LICENSE`).
-/

@[expose] public section

namespace MathlibExt.Analysis.Fourier.ApproximateIdentityRealWanted

open MeasureTheory Filter Topology Real
open scoped Convolution

/-- **Fejér means of the Fourier integral in `L¹(ℝ)`** (FourierAnalysis notes, Section 1,
Theorem 3). For `f ∈ L¹(ℝ)` with `f̂(ξ) = ∫ f(y) e^{-iyξ} dy`, the means
`σ_N(x) = (1/2π) ∫_{-N}^{N} (1 - |ξ/N|)⁺ f̂(ξ) e^{ixξ} dξ` converge to `f` in `L¹` as `N → ∞`. -/
public theorem_wanted tendsto_eLpNorm_sub_fejerMean {f : ℝ → ℂ} (hf : Integrable f) :
    Tendsto (fun N : ℝ => eLpNorm (fun x : ℝ => f x - (1 / (2 * π) : ℂ) *
        ∫ ξ in -N..N, ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
          (∫ y : ℝ, Complex.exp (-(y * ξ * Complex.I)) * f y) * Complex.exp (x * ξ * Complex.I))
        1 volume) atTop (𝓝 0)

end MathlibExt.Analysis.Fourier.ApproximateIdentityRealWanted
