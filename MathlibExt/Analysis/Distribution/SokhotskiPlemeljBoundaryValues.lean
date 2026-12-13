/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Distribution.CauchyPrincipalValue
public import MathlibExt.Analysis.Distribution.PlemeljLimitTemperedDistribution

/-!
# The Sokhotski–Plemelj boundary distributions

The complexified symmetric principal-value pairing of a complex-valued Schwartz function on `ℝ`,
and the boundary distributions `u₊ = (x + i0)⁻¹` and `u₋ = (x - i0)⁻¹`, taken from the proved
existence of the real principal value and of the tempered limits of `φ(x) / (x ± iε)`.

Source: Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution
Theory and Fourier Analysis*, 2nd ed., Springer, 2003, Theorem 3.1.11,
https://doi.org/10.1007/978-3-642-61497-2.
-/

open Filter MeasureTheory Set
open scoped FourierTransform Real Topology

namespace MathlibExt.Analysis.Distribution.SokhotskiPlemeljWanted

open CauchyPrincipalValueWanted PlemeljLimitTemperedDistributionWanted

noncomputable section

/-- Complexification of the symmetric principal-value limit, using the proved real-valued
principal-value theorem on the real and imaginary parts of a Schwartz function. -/
@[expose] public def principalValuePairing (φ : SchwartzMap ℝ ℂ) : ℂ :=
  Complex.ofReal (Classical.choose (cauchyPrincipalValue_exists (φ.postcompCLM Complex.reCLM))) +
    Complex.I *
      Complex.ofReal (Classical.choose (cauchyPrincipalValue_exists (φ.postcompCLM Complex.imCLM)))

/-- For every complex-valued Schwartz function $\varphi$ on $\mathbb R$, the tempered distribution
$u_+$ is defined by $\langle u_+,\varphi\rangle=\lim_{\varepsilon\downarrow0}
\int_{\mathbb R}\varphi(x)/(x+i\varepsilon)\,dx$. -/
@[expose] public def uPlus : TemperedDistribution ℝ ℂ :=
  Classical.choose exists_temperedDistribution_tendsto_inv_add_mul_I.2

/-- For every complex-valued Schwartz function $\varphi$ on $\mathbb R$, the tempered distribution
$u_-$ is defined by $\langle u_-,\varphi\rangle=\lim_{\varepsilon\downarrow0}
\int_{\mathbb R}\varphi(x)/(x-i\varepsilon)\,dx$. -/
@[expose] public def uMinus : TemperedDistribution ℝ ℂ :=
  Classical.choose
    (Classical.choose_spec exists_temperedDistribution_tendsto_inv_add_mul_I.2)

end

end MathlibExt.Analysis.Distribution.SokhotskiPlemeljWanted
