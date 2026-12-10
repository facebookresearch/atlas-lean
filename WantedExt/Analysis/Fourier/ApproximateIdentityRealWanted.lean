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
license/provenance remain in `v1/` (the original license text is `LICENSE-v1`).
-/

@[expose] public section

namespace MathlibExt.Analysis.Fourier.ApproximateIdentityRealWanted

open MeasureTheory Filter Topology Real
open scoped Convolution

/--
**Fejér means of the Fourier integral converge in $L^1(\mathbb{R})$.**
For complex-valued $f \in L^1(\mathbb{R})$ with Fourier transform
$\hat f(\xi) = \int f(y) e^{-iy\xi}\,dy$, the Fejér means
$\sigma_N(x) = \frac{1}{2\pi}\int_{-N}^{N} (1 - |\xi/N|)^+ \hat f(\xi) e^{ix\xi}\,d\xi$ converge to
$f$ in $L^1(\mathbb{R})$ as $N \to \infty$.

Source: D. Jerison, MIT 18.103 (Fall 2013), Fourier Integrals on $L^2(\mathbb{R})$ and
$L^1(\mathbb{R})$, §1, equation (1) and Theorem 3,
<https://math.mit.edu/~jerison/103/handouts/fourierint1.13.pdf>.
-/
public theorem_wanted tendsto_eLpNorm_sub_fejerMean {f : ℝ → ℂ} (hf : Integrable f) :
    Tendsto (fun N : ℝ => eLpNorm (fun x : ℝ => f x - (1 / (2 * π) : ℂ) *
        ∫ ξ in -N..N, ((max (1 - |ξ / N|) 0 : ℝ) : ℂ) *
          (∫ y : ℝ, Complex.exp (-(y * ξ * Complex.I)) * f y) * Complex.exp (x * ξ * Complex.I))
        1 volume) atTop (𝓝 0)

end MathlibExt.Analysis.Fourier.ApproximateIdentityRealWanted
