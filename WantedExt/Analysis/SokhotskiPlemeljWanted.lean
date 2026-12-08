/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Distribution.CauchyPrincipalValue
public import MathlibExt.Analysis.Distribution.PlemeljLimitTemperedDistribution
public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Basic.Real.Sign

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

/-- **Sokhotski–Plemelj identity and one-sided Fourier transforms.** The boundary distributions
`uPlus = (x + i0)⁻¹` and `uMinus = (x - i0)⁻¹` act on complex-valued Schwartz functions by
`pv(1/x) ∓ iπδ₀`, where the principal value is the limit of symmetric truncations. Their jump
is `-2πiδ₀`. For positive `ε`, the Fourier transforms of the regularized kernels are the
positive and negative half-line densities `-2πi exp(-2πεw)` and `2πi exp(2πεw)`, respectively.
The boundary transforms are `-2πi H(w)` and `2πi H(-w)`, with exact distributional supports
`[0, ∞)` and `(-∞, 0]`, and the principal-value transform is `-iπ sign(w)`.

Here `H = 1_(0,∞)`. Half-line densities are specified by their Lebesgue pairings against every
Schwartz test, so their value at zero does not affect the distributions. Mathlib's Fourier
transform uses `exp(-2πixw)`, related to the source's `exp(-ixξ)` by `ξ = 2πw`; hence the damping
contains `2π`. The distribution pairing is bilinear, with `𝓕 u ψ = u (𝓕 ψ)` and no conjugation.

Source: Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution
Theory and Fourier Analysis*, 2nd ed., Springer, 2003, Theorem 3.1.11 and Example 7.1.17,
https://doi.org/10.1007/978-3-642-61497-2. -/
theorem_wanted sokhotskiPlemelj_and_fourier :
    ∃ pv : TemperedDistribution ℝ ℂ,
      (∀ φ : SchwartzMap ℝ ℂ,
        pv φ = principalValuePairing φ ∧
        Tendsto (fun ε : ℝ => ∫ x in {x : ℝ | ε ≤ |x|}, φ x / (x : ℂ))
          (nhdsWithin 0 (Ioi 0)) (nhds (pv φ)) ∧
        Tendsto (fun ε : ℝ => uPlusEps ε φ)
          (nhdsWithin 0 (Ioi 0)) (nhds (uPlus φ)) ∧
        Tendsto (fun ε : ℝ => uMinusEps ε φ)
          (nhdsWithin 0 (Ioi 0)) (nhds (uMinus φ))) ∧
      uPlus = pv - ((π : ℂ) * Complex.I) • TemperedDistribution.delta (0 : ℝ) ∧
      uMinus = pv + ((π : ℂ) * Complex.I) • TemperedDistribution.delta (0 : ℝ) ∧
      uPlus - uMinus = (-(2 * (π : ℂ) * Complex.I)) •
        TemperedDistribution.delta (0 : ℝ) ∧
      (∀ ψ : SchwartzMap ℝ ℂ,
        (𝓕 uPlus) ψ = -(2 * (π : ℂ) * Complex.I) * (∫ w in Ioi (0 : ℝ), ψ w)) ∧
      (∀ ψ : SchwartzMap ℝ ℂ,
        (𝓕 uMinus) ψ = (2 * (π : ℂ) * Complex.I) * (∫ w in Iio (0 : ℝ), ψ w)) ∧
      Distribution.dsupport (fun φ : SchwartzMap ℝ ℂ => (𝓕 uPlus) φ) = Ici (0 : ℝ) ∧
      Distribution.dsupport (fun φ : SchwartzMap ℝ ℂ => (𝓕 uMinus) φ) = Iic (0 : ℝ) ∧
      (∀ ψ : SchwartzMap ℝ ℂ,
        (𝓕 pv) ψ = -((π : ℂ) * Complex.I) *
          (∫ w : ℝ, (Real.sign w : ℂ) * ψ w)) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ uPlusε uMinusε : TemperedDistribution ℝ ℂ,
          (∀ φ : SchwartzMap ℝ ℂ, uPlusε φ = uPlusEps ε φ) ∧
          (∀ φ : SchwartzMap ℝ ℂ, uMinusε φ = uMinusEps ε φ) ∧
          (∀ ψ : SchwartzMap ℝ ℂ,
            (𝓕 uPlusε) ψ = -(2 * (π : ℂ) * Complex.I) *
              (∫ w in Ioi (0 : ℝ), (Real.exp (-2 * π * ε * w) : ℂ) * ψ w)) ∧
          (∀ ψ : SchwartzMap ℝ ℂ,
            (𝓕 uMinusε) ψ = (2 * (π : ℂ) * Complex.I) *
              (∫ w in Iio (0 : ℝ), (Real.exp (2 * π * ε * w) : ℂ) * ψ w)))

end

end MathlibExt.Analysis.Distribution.SokhotskiPlemeljWanted
