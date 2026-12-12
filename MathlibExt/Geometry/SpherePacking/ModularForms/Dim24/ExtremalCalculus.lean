/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.Discriminant.Basic
public import MathlibExt.NumberTheory.ModularForms.Quasimodular.E2
public import MathlibExt.NumberTheory.ModularForms.Quasimodular.Eisenstein
public import MathlibExt.NumberTheory.ModularForms.SerreDerivative.AntiSerreDerPos
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import MathlibExt.NumberTheory.ModularForms.ThetaConstants.SerreDerivative

/-!
# Derivatives of polynomials in `E₂`, `E₄`, `E₆`, `H₂`, `H₄`

The derivative `D = (2πi)⁻¹ d/dz` acts on the quasimodular forms `E₂`, `E₄`, `E₆` by Ramanujan's
equations and on the theta constants `H₂`, `H₄` by their Serre derivative identities. To
differentiate a polynomial in these functions we compute the complex derivative of
`w ↦ F (ofComplex w)` with the `HasDerivAt` calculus, starting from the derivatives of the
generators recorded here.

We also prove the positivity lemma for antiderivatives on the imaginary axis [Lee, Prop. 3.2]:
a holomorphic function, real on the imaginary axis, whose restriction tends to `0` at `i∞` and
whose derivative `D F` is positive on the axis, is itself positive on the axis.

## Main statements

* `D_eq_of_hasDerivAt`: read off `D F z` from a derivative of `w ↦ F (ofComplex w)`.
* `hasDerivAt_ofComplex`: the derivative of `w ↦ F (ofComplex w)` for holomorphic `F`.
* `hasDerivAt_E₂`, `hasDerivAt_E₄`, `hasDerivAt_E₆`, `hasDerivAt_H₂`, `hasDerivAt_H₄`,
  `hasDerivAt_Δ`: the derivatives of the generators.
* `resToImagAxis_pos_of_D_pos`: the antiderivative positivity lemma [Lee, Prop. 3.2].

## References

* [Lee] S. Lee, *Algebraic proof of modular form inequalities for optimal sphere packings*,
  arXiv:2406.14659, Section 3.
-/

namespace MathlibExt.Geometry.SpherePacking.Dim24
open ModularForm (E₄ E₆)
open Derivative
open EisensteinSeries

open MathlibExt.Discriminant MathlibExt.ImaginaryAxis MathlibExt.Quasimodular
  MathlibExt.SerreDerivative MathlibExt.ThetaConstants

open UpperHalfPlane hiding I
open Complex Filter Topology

open scoped Real ModularForm Manifold Derivative

noncomputable section

/-- Let $F : \mathbb{H} \to \mathbb{C}$, $z \in \mathbb{H}$ and $v \in \mathbb{C}$. If the function
$w \mapsto F(w)$, extended from $\mathbb{H}$ to $\mathbb{C}$ by `UpperHalfPlane.ofComplex`, has
complex derivative $2\pi i\,v$ at $z$, then $(DF)(z) = v$, where
$D = \frac{1}{2\pi i}\frac{d}{dz}$. -/
public theorem D_eq_of_hasDerivAt {F : ℍ → ℂ} {z : ℍ} {v : ℂ}
    (h : HasDerivAt (fun w : ℂ => F (ofComplex w)) (2 * π * I * v) (z : ℂ)) : D F z = v := by
  change (2 * π * I)⁻¹ * deriv (fun w : ℂ => F (ofComplex w)) (z : ℂ) = v
  rw [h.deriv, inv_mul_cancel_left₀ two_pi_I_ne_zero]

/-- For holomorphic $F : \mathbb{H} \to \mathbb{C}$ and $z \in \mathbb{H}$, the function
$w \mapsto F(w)$, extended from $\mathbb{H}$ to $\mathbb{C}$ by `UpperHalfPlane.ofComplex`, has
complex derivative $2\pi i\,(DF)(z)$ at $z$, where $D = \frac{1}{2\pi i}\frac{d}{dz}$. -/
public theorem hasDerivAt_ofComplex {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (z : ℍ) :
    HasDerivAt (fun w : ℂ => F (ofComplex w)) (2 * π * I * D F z) (z : ℂ) := by
  have h := (UpperHalfPlane.mdifferentiableAt_iff.mp (hF z)).hasDerivAt
  have hD : 2 * π * I * D F z = deriv (F ∘ ofComplex) (z : ℂ) := by
    change 2 * π * I * ((2 * π * I)⁻¹ * deriv (F ∘ ofComplex) (z : ℂ)) = _
    rw [mul_inv_cancel_left₀ two_pi_I_ne_zero]
  rw [hD]
  exact h

/-- A variant of `hasDerivAt_ofComplex` with the value of $(DF)(z)$ supplied: if
$F : \mathbb{H} \to \mathbb{C}$ is holomorphic, $z \in \mathbb{H}$ and $(DF)(z) = v$, where
$D = \frac{1}{2\pi i}\frac{d}{dz}$, then $w \mapsto F(w)$, extended from $\mathbb{H}$ to
$\mathbb{C}$ by `UpperHalfPlane.ofComplex`, has complex derivative $2\pi i\,v$ at $z$. -/
public theorem hasDerivAt_ofComplex_of_D_eq {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    {z : ℍ} {v : ℂ} (hv : D F z = v) :
    HasDerivAt (fun w : ℂ => F (ofComplex w)) (2 * π * I * v) (z : ℂ) :=
  hv ▸ hasDerivAt_ofComplex hF z

/-- Ramanujan's equation for $E_2$ at a point: for $z \in \mathbb{H}$,
$(DE_2)(z) = (E_2(z)^2 - E_4(z))/12$, where $D = \frac{1}{2\pi i}\frac{d}{dz}$. -/
public theorem _root_.MathlibExt.Quasimodular.D_E₂_apply
    (z : ℍ) : D E2 z = (E2 z ^ 2 - E₄ z) / 12 := by
  rw [normalizedDerivOfComplex_E₂]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, smul_eq_mul]
  ring

/-- Ramanujan's equation for $E_4$ at a point: for $z \in \mathbb{H}$,
$(DE_4)(z) = (E_2(z) E_4(z) - E_6(z))/3$, where $D = \frac{1}{2\pi i}\frac{d}{dz}$. -/
public theorem _root_.MathlibExt.Quasimodular.D_E₄_apply
    (z : ℍ) : D (E₄ : ℍ → ℂ) z = (E2 z * E₄ z - E₆ z) / 3 := by
  rw [normalizedDerivOfComplex_E₄]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
  ring

/-- Ramanujan's equation for $E_6$ at a point: for $z \in \mathbb{H}$,
$(DE_6)(z) = (E_2(z) E_6(z) - E_4(z)^2)/2$, where $D = \frac{1}{2\pi i}\frac{d}{dz}$. -/
public theorem _root_.MathlibExt.Quasimodular.D_E₆_apply
    (z : ℍ) : D (E₆ : ℍ → ℂ) z = (E2 z * E₆ z - E₄ z ^ 2) / 2 := by
  rw [normalizedDerivOfComplex_E₆]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul]
  ring

/-- The derivative of `H₂` at a point: `D H₂ = (E₂ H₂ + H₂² + 2 H₂ H₄) / 6`. -/
private theorem D_H₂_apply (z : ℍ) : D H₂ z = (E2 z * H₂ z + H₂ z ^ 2 + 2 * H₂ z * H₄ z) / 6 := by
  have h := congrFun serreDerivative_H₂ z
  simp only [serreDerivative_apply, Pi.smul_apply, Pi.mul_apply, Pi.add_apply, smul_eq_mul] at h
  linear_combination h

/-- The derivative of `H₄` at a point: `D H₄ = (E₂ H₄ - 2 H₂ H₄ - H₄²) / 6`. -/
private theorem D_H₄_apply (z : ℍ) : D H₄ z = (E2 z * H₄ z - 2 * H₂ z * H₄ z - H₄ z ^ 2) / 6 := by
  have h := congrFun serreDerivative_H₄ z
  simp only [serreDerivative_apply, Pi.smul_apply, Pi.mul_apply, Pi.add_apply, smul_eq_mul] at h
  linear_combination h

/-- For $z \in \mathbb{H}$, the function $w \mapsto E_2(w)$, extended from $\mathbb{H}$ to
$\mathbb{C}$ by `UpperHalfPlane.ofComplex`, has complex derivative
$2\pi i\,(E_2(z)^2 - E_4(z))/12$ at $z$. -/
public theorem hasDerivAt_E₂ (z : ℍ) :
    HasDerivAt (fun w : ℂ => E2 (ofComplex w)) (2 * π * I * ((E2 z ^ 2 - E₄ z) / 12)) z :=
  hasDerivAt_ofComplex_of_D_eq E2_mdifferentiable (D_E₂_apply z)

/-- For $z \in \mathbb{H}$, the function $w \mapsto E_4(w)$, extended from $\mathbb{H}$ to
$\mathbb{C}$ by `UpperHalfPlane.ofComplex`, has complex derivative
$2\pi i\,(E_2(z) E_4(z) - E_6(z))/3$ at $z$. -/
public theorem hasDerivAt_E₄ (z : ℍ) :
    HasDerivAt (fun w : ℂ => E₄ (ofComplex w)) (2 * π * I * ((E2 z * E₄ z - E₆ z) / 3)) z :=
  hasDerivAt_ofComplex_of_D_eq E₄.holo' (D_E₄_apply z)

/-- For $z \in \mathbb{H}$, the function $w \mapsto E_6(w)$, extended from $\mathbb{H}$ to
$\mathbb{C}$ by `UpperHalfPlane.ofComplex`, has complex derivative
$2\pi i\,(E_2(z) E_6(z) - E_4(z)^2)/2$ at $z$. -/
public theorem hasDerivAt_E₆ (z : ℍ) :
    HasDerivAt (fun w : ℂ => E₆ (ofComplex w)) (2 * π * I * ((E2 z * E₆ z - E₄ z ^ 2) / 2)) z :=
  hasDerivAt_ofComplex_of_D_eq E₆.holo' (D_E₆_apply z)

/-- For $z \in \mathbb{H}$, the function $w \mapsto H_2(w)$, extended from $\mathbb{H}$ to
$\mathbb{C}$ by `UpperHalfPlane.ofComplex`, has complex derivative
$2\pi i\,(E_2(z) H_2(z) + H_2(z)^2 + 2 H_2(z) H_4(z))/6$ at $z$, where $H_2 = \Theta_2^4$ and
$H_4 = \Theta_4^4$. -/
public theorem hasDerivAt_H₂ (z : ℍ) :
    HasDerivAt (fun w : ℂ => H₂ (ofComplex w))
      (2 * π * I * ((E2 z * H₂ z + H₂ z ^ 2 + 2 * H₂ z * H₄ z) / 6)) z :=
  hasDerivAt_ofComplex_of_D_eq mdifferentiable_H₂ (D_H₂_apply z)

/-- For $z \in \mathbb{H}$, the function $w \mapsto H_4(w)$, extended from $\mathbb{H}$ to
$\mathbb{C}$ by `UpperHalfPlane.ofComplex`, has complex derivative
$2\pi i\,(E_2(z) H_4(z) - 2 H_2(z) H_4(z) - H_4(z)^2)/6$ at $z$, where $H_2 = \Theta_2^4$ and
$H_4 = \Theta_4^4$. -/
public theorem hasDerivAt_H₄ (z : ℍ) :
    HasDerivAt (fun w : ℂ => H₄ (ofComplex w))
      (2 * π * I * ((E2 z * H₄ z - 2 * H₂ z * H₄ z - H₄ z ^ 2) / 6)) z :=
  hasDerivAt_ofComplex_of_D_eq mdifferentiable_H₄ (D_H₄_apply z)

/-- For $z \in \mathbb{H}$, the function $w \mapsto \Delta(w)$, extended from $\mathbb{H}$ to
$\mathbb{C}$ by `UpperHalfPlane.ofComplex`, has complex derivative $2\pi i\,E_2(z)\,\Delta(z)$
at $z$. -/
public theorem hasDerivAt_Δ (z : ℍ) :
    HasDerivAt (fun w : ℂ => Δ (ofComplex w)) (2 * π * I * (E2 z * Δ z)) z :=
  hasDerivAt_ofComplex_of_D_eq Δ_mdifferentiable (congrFun
      ModularForm.normalizedDerivOfComplex_discriminant z)

/-! ### Positivity of antiderivatives on the imaginary axis -/

/-- A function strictly decreasing on `(0, ∞)` with limit `0` at `∞` is positive on `(0, ∞)`. -/
private lemma pos_of_strictAntiOn_of_tendsto_zero {g : ℝ → ℝ}
    (hg : StrictAntiOn g (Set.Ioi 0)) (hlim : Tendsto g atTop (𝓝 0)) {t : ℝ} (ht : 0 < t) :
    0 < g t := by
  have hle : 0 ≤ g (t + 1) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (t + 1)] with s hs
    exact hg.antitoneOn (by simp only [Set.mem_Ioi]; linarith)
      (by simp only [Set.mem_Ioi]; linarith) hs
  exact hle.trans_lt (hg ht (by simp only [Set.mem_Ioi]; linarith) (by linarith))

/-- [Lee, Prop. 3.2] Let $F : \mathbb{H} \to \mathbb{C}$ be holomorphic, with $F(it)$ real for every
$t > 0$ and $F(it) \to 0$ as $t \to \infty$. If $(DF)(it)$ is real and positive for every $t > 0$,
where $D = \frac{1}{2\pi i}\frac{d}{dz}$, then $F(it)$ is real and positive for every $t > 0$. -/
public theorem _root_.MathlibExt.ImaginaryAxis.resToImagAxis_pos_of_D_pos
    {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F)
    (hreal : ResToImagAxis.Real F) (hlim : Tendsto F.resToImagAxis atTop (𝓝 0))
    (hD : ResToImagAxis.Pos (D F)) : ResToImagAxis.Pos F := by
  refine ⟨hreal, fun t ht => ?_⟩
  have hanti : StrictAntiOn (fun s => (F.resToImagAxis s).re) (Set.Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0) (fun s hs => ?_) (fun s hs => ?_)
    · exact (hasDerivAt_re_resToImagAxis F hF s hs).continuousAt.continuousWithinAt
    · rw [interior_Ioi] at hs
      rw [(hasDerivAt_re_resToImagAxis F hF s hs).deriv]
      have hpos := hD.2 s hs
      nlinarith [Real.pi_pos]
  have hlim' : Tendsto (fun s => (F.resToImagAxis s).re) atTop (𝓝 0) := by
    have h := (Complex.continuous_re.tendsto 0).comp hlim
    rw [Complex.zero_re] at h
    exact h
  exact pos_of_strictAntiOn_of_tendsto_zero hanti hlim' ht

end

end MathlibExt.Geometry.SpherePacking.Dim24
