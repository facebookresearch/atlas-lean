/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePacking.ModularForms.Dim24.AsymptoticsQSeries
public import MathlibExt.Geometry.SpherePacking.ModularForms.Dim24.ExtremalCalculus
public import MathlibExt.NumberTheory.ModularForms.ImaginaryAxis.Restriction
public import MathlibExt.NumberTheory.ModularForms.Quasimodular.Eisenstein
public import MathlibExt.NumberTheory.ModularForms.ThetaConstants.SlashActions
import MathlibExt.NumberTheory.ModularForms.ThetaConstants.LevelOneTwoIdentities
import MathlibExt.Tactic.FunPropExt

/-!
# Extremal quasimodular forms

Lee describes the quasimodular forms needed for the 24-dimensional sphere packing inequalities
through extremal quasimodular forms `X_{w,s}` of weight `w` and depth `s` for `SL₂(ℤ)`
[Lee, Lemma 4.1, Thm. 4.3, Prop. 4.6]. We use, normalized to leading coefficient `1`,

* `X₄,₂ = (E₄ - E₂²) / 288 = ∑ n σ₁(n) qⁿ`,
* `X₆,₁ = (E₂ E₄ - E₆) / 720 = ∑ n σ₃(n) qⁿ`,
* `X₈,₁ = (E₄² - E₂ E₆) / 1008 = ∑ n σ₅(n) qⁿ`,
* `X₈,₂ = (5 E₄² + 2 E₂ E₆ - 7 E₂² E₄) / 362880 = q² + 16 q³ + ⋯`,
* `X₁₂,₁ = E₄³ / 798336 + E₆² / 570240 - E₂ E₄ E₆ / 332640 = q² + 56 q³ + ⋯`.

They satisfy `D X₈,₂ = 2 X₄,₂ X₆,₁` [Lee, (46)] and `D X₁₂,₁ = 2 X₆,₁ X₈,₁` [Lee, (38)], and all
five are positive on the imaginary axis: the first three have positive `q`-coefficients, and the
last two follow by the antiderivative lemma [Lee, Prop. 3.2].

## Main definitions

* `X₄₂`, `X₆₁`, `X₈₁`, `X₈₂`, `X₁₂₁`: the forms above.

## Main statements

* `D_X₈₂`, `D_X₁₂₁`: [Lee, (46)] and [Lee, (38)].
* `X₄₂_eq_qSeries`, `X₆₁_eq_qSeries`, `X₈₁_eq_qSeries`: the `q`-expansions `∑ n σₖ(n) qⁿ`.
* `X₈₂_eq`, `X₁₂₁_eq`: `X₈,₂ = (E₄ X₄,₂ - E₂ X₆,₁) / 252`, `X₁₂,₁ = (E₄ X₈,₁ - E₆ X₆,₁) / 792`.
* `X₄₂_pos`, `X₆₁_pos`, `X₈₁_pos`, `X₈₂_pos`, `X₁₂₁_pos`: positivity on the imaginary axis.

## References

* [Lee] S. Lee, *Algebraic proof of modular form inequalities for optimal sphere packings*,
  arXiv:2406.14659, Sections 3 and 4.
-/

namespace MathlibExt.Geometry.SpherePacking.Dim24
open scoped MathlibExt.FunPropExt
open ModularForm (E₄ E₆)
open EisensteinSeries

open MathlibExt.Discriminant MathlibExt.ImaginaryAxis MathlibExt.Quasimodular
  MathlibExt.SerreDerivative MathlibExt.ThetaConstants

open MathlibExt.QSeries
open UpperHalfPlane hiding I
open Complex Filter Topology

open scoped Real ModularForm Manifold Derivative

noncomputable section

/-- The extremal quasimodular form $X_{4,2}$ of weight $4$ and depth $2$ [Lee, Lemma 4.1]: for
$z \in \mathbb{H}$, $X_{4,2}(z) = (E_4(z) - E_2(z)^2)/288$. -/
@[expose] public def X₄₂ (z : ℍ) : ℂ := (E₄ z - E2 z ^ 2) / 288

/-- The extremal quasimodular form $X_{6,1}$ of weight $6$ and depth $1$ [Lee, Lemma 4.1]: for
$z \in \mathbb{H}$, $X_{6,1}(z) = (E_2(z) E_4(z) - E_6(z))/720$. -/
@[expose] public def X₆₁ (z : ℍ) : ℂ := (E2 z * E₄ z - E₆ z) / 720

/-- The extremal quasimodular form $X_{8,1}$ of weight $8$ and depth $1$ [Lee, Lemma 4.1]: for
$z \in \mathbb{H}$, $X_{8,1}(z) = (E_4(z)^2 - E_2(z) E_6(z))/1008$. -/
@[expose] public def X₈₁ (z : ℍ) : ℂ := (E₄ z ^ 2 - E2 z * E₆ z) / 1008

/-- The extremal quasimodular form $X_{8,2}$ of weight $8$ and depth $2$ [Lee, Prop. 4.6]: for
$z \in \mathbb{H}$,
$X_{8,2}(z) = \big(5 E_4(z)^2 + 2 E_2(z) E_6(z) - 7 E_2(z)^2 E_4(z)\big)/362880$. -/
@[expose] public def X₈₂ (z : ℍ) : ℂ :=
  (5 * E₄ z ^ 2 + 2 * E2 z * E₆ z - 7 * E2 z ^ 2 * E₄ z) / 362880

/-- The extremal quasimodular form $X_{12,1}$ of weight $12$ and depth $1$ [Lee, Thm. 4.3]: for
$z \in \mathbb{H}$,
$X_{12,1}(z) = E_4(z)^3/798336 + E_6(z)^2/570240 - E_2(z) E_4(z) E_6(z)/332640$. -/
@[expose] public def X₁₂₁ (z : ℍ) : ℂ :=
  E₄ z ^ 3 / 798336 + E₆ z ^ 2 / 570240 - E2 z * E₄ z * E₆ z / 332640

/-! ### Holomorphy -/

private lemma E₂_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) E2 := E2_mdifferentiable

private lemma E₄_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (E₄ : ℍ → ℂ) := E₄.holo'

private lemma E₆_md : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (E₆ : ℍ → ℂ) := E₆.holo'

/-- `X₄,₂` is holomorphic on `ℍ`. -/
private theorem X₄₂_mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) X₄₂ := by
  have h : X₄₂ = (288⁻¹ : ℂ) • ((E₄ : ℍ → ℂ) - E2 ^ 2) := by
    funext z
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.pow_apply, smul_eq_mul, X₄₂]
    ring
  rw [h]
  exact (E₄_md.sub (E₂_md.pow 2)).const_smul _

/-- `X₆,₁` is holomorphic on `ℍ`. -/
private theorem X₆₁_mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) X₆₁ := by
  have h : X₆₁ = (720⁻¹ : ℂ) • (E2 * (E₄ : ℍ → ℂ) - (E₆ : ℍ → ℂ)) := by
    funext z
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul, X₆₁]
    ring
  rw [h]
  exact ((E₂_md.mul E₄_md).sub E₆_md).const_smul _

/-- `X₈,₁` is holomorphic on `ℍ`. -/
private theorem X₈₁_mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) X₈₁ := by
  have h : X₈₁ = (1008⁻¹ : ℂ) • ((E₄ : ℍ → ℂ) ^ 2 - E2 * (E₆ : ℍ → ℂ)) := by
    funext z
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul, X₈₁]
    ring
  rw [h]
  exact ((E₄_md.pow 2).sub (E₂_md.mul E₆_md)).const_smul _

/-- `X₈,₂` is holomorphic on `ℍ`. -/
private theorem X₈₂_mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) X₈₂ := by
  have h : X₈₂ = (362880⁻¹ : ℂ) • ((5 : ℂ) • (E₄ : ℍ → ℂ) ^ 2 + (2 : ℂ) • (E2 * (E₆ : ℍ → ℂ)) -
      (7 : ℂ) • (E2 ^ 2 * (E₄ : ℍ → ℂ))) := by
    funext z
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
      smul_eq_mul, X₈₂]
    ring
  rw [h]
  exact ((((E₄_md.pow 2).const_smul _).add ((E₂_md.mul E₆_md).const_smul _)).sub
    (((E₂_md.pow 2).mul E₄_md).const_smul _)).const_smul _

/-- `X₁₂,₁` is holomorphic on `ℍ`. -/
private theorem X₁₂₁_mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) X₁₂₁ := by
  have h : X₁₂₁ = (798336⁻¹ : ℂ) • (E₄ : ℍ → ℂ) ^ 3 + (570240⁻¹ : ℂ) • (E₆ : ℍ → ℂ) ^ 2 -
      (332640⁻¹ : ℂ) • (E2 * (E₄ : ℍ → ℂ) * (E₆ : ℍ → ℂ)) := by
    funext z
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply,
      smul_eq_mul, X₁₂₁]
    ring
  rw [h]
  exact (((E₄_md.pow 3).const_smul _).add ((E₆_md.pow 2).const_smul _)).sub
    (((E₂_md.mul E₄_md).mul E₆_md).const_smul _)

/-! ### Derivatives -/

/-- The derivative of `X₄,₂`: `D X₄,₂ = (3 E₂ E₄ - 2 E₆ - E₂³) / 1728`. -/
private theorem D_X₄₂ (z : ℍ) :
    D X₄₂ z = (3 * E2 z * E₄ z - 2 * E₆ z - E2 z ^ 3) / 1728 := by
  have h := ((hasDerivAt_E₄ z).sub ((hasDerivAt_E₂ z).pow 2)).div_const 288
  simp only [ofComplex_apply, Nat.cast_ofNat, Nat.reduceSub,
    pow_one] at h
  exact D_eq_of_hasDerivAt (F := X₄₂) (h.congr_deriv (by ring))

/-- The derivative of `X₆,₁`: `D X₆,₁ = (E₄² - 2 E₂ E₆ + E₂² E₄) / 1728`. -/
private theorem D_X₆₁ (z : ℍ) :
    D X₆₁ z = (E₄ z ^ 2 - 2 * E2 z * E₆ z + E2 z ^ 2 * E₄ z) / 1728 := by
  have h := (((hasDerivAt_E₂ z).mul (hasDerivAt_E₄ z)).sub (hasDerivAt_E₆ z)).div_const 720
  simp only [ofComplex_apply] at h
  exact D_eq_of_hasDerivAt (F := X₆₁) (h.congr_deriv (by ring))

/-- The derivative of `X₈,₁`: `D X₈,₁ = (2 E₂ E₄² - E₄ E₆ - E₂² E₆) / 1728`. -/
private theorem D_X₈₁ (z : ℍ) :
    D X₈₁ z = (2 * E2 z * E₄ z ^ 2 - E₄ z * E₆ z - E2 z ^ 2 * E₆ z) / 1728 := by
  have h := (((hasDerivAt_E₄ z).pow 2).sub ((hasDerivAt_E₂ z).mul (hasDerivAt_E₆ z))).div_const
    1008
  simp only [ofComplex_apply, Nat.cast_ofNat, Nat.reduceSub,
    pow_one] at h
  exact D_eq_of_hasDerivAt (F := X₈₁) (h.congr_deriv (by ring))

/-- [Lee, (46)] For $z \in \mathbb{H}$, $(DX_{8,2})(z) = 2\,X_{4,2}(z)\,X_{6,1}(z)$, where
$D = \frac{1}{2\pi i}\frac{d}{dz}$. -/
public theorem D_X₈₂ (z : ℍ) : D X₈₂ z = 2 * X₄₂ z * X₆₁ z := by
  have h := (((((hasDerivAt_E₄ z).pow 2).const_mul 5).add
    (((hasDerivAt_E₂ z).const_mul 2).mul (hasDerivAt_E₆ z))).sub
    ((((hasDerivAt_E₂ z).pow 2).const_mul 7).mul (hasDerivAt_E₄ z))).div_const 362880
  simp only [Pi.pow_apply, ofComplex_apply, Nat.cast_ofNat, Nat.reduceSub,
    pow_one] at h
  exact D_eq_of_hasDerivAt (F := X₈₂) (h.congr_deriv (by unfold X₄₂ X₆₁; ring))

/-- [Lee, (38)] with $w = 12$: for $z \in \mathbb{H}$, $(DX_{12,1})(z) = 2\,X_{6,1}(z)\,X_{8,1}(z)$,
where $D = \frac{1}{2\pi i}\frac{d}{dz}$. -/
public theorem D_X₁₂₁ (z : ℍ) : D X₁₂₁ z = 2 * X₆₁ z * X₈₁ z := by
  have h := ((((hasDerivAt_E₄ z).pow 3).div_const 798336).add
    (((hasDerivAt_E₆ z).pow 2).div_const 570240)).sub
    ((((hasDerivAt_E₂ z).mul (hasDerivAt_E₄ z)).mul (hasDerivAt_E₆ z)).div_const 332640)
  simp only [Pi.pow_apply, Pi.mul_apply, ofComplex_apply, Nat.cast_ofNat, Nat.reduceSub,
    pow_one] at h
  exact D_eq_of_hasDerivAt (F := X₁₂₁) (h.congr_deriv (by unfold X₆₁ X₈₁; ring))

/-- For $z \in \mathbb{H}$, the function $w \mapsto X_{6,1}(w)$, extended from $\mathbb{H}$ to
$\mathbb{C}$ by `UpperHalfPlane.ofComplex`, has complex derivative
$2\pi i\,\big(E_4(z)^2 - 2 E_2(z) E_6(z) + E_2(z)^2 E_4(z)\big)/1728$ at $z$. -/
public theorem hasDerivAt_X₆₁ (z : ℍ) :
    HasDerivAt (fun w : ℂ => X₆₁ (ofComplex w))
      (2 * π * I * ((E₄ z ^ 2 - 2 * E2 z * E₆ z + E2 z ^ 2 * E₄ z) / 1728)) z :=
  hasDerivAt_ofComplex_of_D_eq X₆₁_mdifferentiable (D_X₆₁ z)

/-- For $z \in \mathbb{H}$, the function $w \mapsto X_{12,1}(w)$, extended from $\mathbb{H}$ to
$\mathbb{C}$ by `UpperHalfPlane.ofComplex`, has complex derivative
$2\pi i \cdot 2\,X_{6,1}(z)\,X_{8,1}(z)$ at $z$. -/
public theorem hasDerivAt_X₁₂₁ (z : ℍ) :
    HasDerivAt (fun w : ℂ => X₁₂₁ (ofComplex w)) (2 * π * I * (2 * X₆₁ z * X₈₁ z)) z :=
  hasDerivAt_ofComplex_of_D_eq X₁₂₁_mdifferentiable (D_X₁₂₁ z)

/-! ### Algebraic relations -/

/-- For $z \in \mathbb{H}$, $X_{8,2}(z) = \big(E_4(z)\,X_{4,2}(z) - E_2(z)\,X_{6,1}(z)\big)/252$. -/
public theorem X₈₂_eq (z : ℍ) : X₈₂ z = (E₄ z * X₄₂ z - E2 z * X₆₁ z) / 252 := by
  unfold X₈₂ X₄₂ X₆₁
  ring

/-- For $z \in \mathbb{H}$,
$X_{12,1}(z) = \big(E_4(z)\,X_{8,1}(z) - E_6(z)\,X_{6,1}(z)\big)/792$. -/
public theorem X₁₂₁_eq (z : ℍ) : X₁₂₁ z = (E₄ z * X₈₁ z - E₆ z * X₆₁ z) / 792 := by
  unfold X₁₂₁ X₈₁ X₆₁
  ring

/-! ### `q`-expansions -/

/-- The $q$-expansion of $X_{4,2}$: for $z \in \mathbb{H}$,
$X_{4,2}(z) = \sum_{n \ge 0} n\,\sigma_1(n)\,e^{2\pi i n z}$ (the term $n = 0$ is $0$). -/
public theorem X₄₂_eq_qSeries : X₄₂ = qSeries (nSigmaCoeff 1) := by
  funext z
  have hE : E2 = qSeries e₂Coeff := funext E₂_eq_qSeries
  have hD := isPolyBounded_e₂Coeff.D_qSeries z
  rw [← hE, D_E₂_apply] at hD
  have hc : nSigmaCoeff 1 = fun n : ℕ => (-1 / 24 : ℂ) * ((n : ℂ) * e₂Coeff n) := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [nSigmaCoeff]
    · simp only [nSigmaCoeff, e₂Coeff, Nat.pos_iff_ne_zero.mp hn, ↓reduceIte]
      ring
  rw [hc, qSeries_const_mul, ← hD, X₄₂]
  ring

/-- The $q$-expansion of $X_{6,1}$: for $z \in \mathbb{H}$,
$X_{6,1}(z) = \sum_{n \ge 0} n\,\sigma_3(n)\,e^{2\pi i n z}$ (the term $n = 0$ is $0$). -/
public theorem X₆₁_eq_qSeries : X₆₁ = qSeries (nSigmaCoeff 3) := by
  funext z
  have hE : (E₄ : ℍ → ℂ) = qSeries e₄Coeff := funext E₄_eq_qSeries
  have hD := isPolyBounded_e₄Coeff.D_qSeries z
  rw [← hE, D_E₄_apply] at hD
  have hc : nSigmaCoeff 3 = fun n : ℕ => (1 / 240 : ℂ) * ((n : ℂ) * e₄Coeff n) := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [nSigmaCoeff]
    · simp only [nSigmaCoeff, e₄Coeff, Nat.pos_iff_ne_zero.mp hn, ↓reduceIte]
      ring
  rw [hc, qSeries_const_mul, ← hD, X₆₁]
  ring

/-- The $q$-expansion of $X_{8,1}$: for $z \in \mathbb{H}$,
$X_{8,1}(z) = \sum_{n \ge 0} n\,\sigma_5(n)\,e^{2\pi i n z}$ (the term $n = 0$ is $0$). -/
public theorem X₈₁_eq_qSeries : X₈₁ = qSeries (nSigmaCoeff 5) := by
  funext z
  have hE : (E₆ : ℍ → ℂ) = qSeries e₆Coeff := funext E₆_eq_qSeries
  have hD := isPolyBounded_e₆Coeff.D_qSeries z
  rw [← hE, D_E₆_apply] at hD
  have hc : nSigmaCoeff 5 = fun n : ℕ => (-1 / 504 : ℂ) * ((n : ℂ) * e₆Coeff n) := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [nSigmaCoeff]
    · simp only [nSigmaCoeff, e₆Coeff, Nat.pos_iff_ne_zero.mp hn, ↓reduceIte]
      ring
  rw [hc, qSeries_const_mul, ← hD, X₈₁]
  ring

/-! ### Positivity on the imaginary axis -/

/-- $X_{4,2}(it)$ is real and positive for every $t > 0$. -/
public theorem X₄₂_pos : ResToImagAxis.Pos X₄₂ :=
  X₄₂_eq_qSeries ▸ qSeries_nSigmaCoeff_pos 1

/-- $X_{6,1}(it)$ is real and positive for every $t > 0$. -/
public theorem X₆₁_pos : ResToImagAxis.Pos X₆₁ :=
  X₆₁_eq_qSeries ▸ qSeries_nSigmaCoeff_pos 3

/-- $X_{8,1}(it)$ is real and positive for every $t > 0$. -/
public theorem X₈₁_pos : ResToImagAxis.Pos X₈₁ :=
  X₈₁_eq_qSeries ▸ qSeries_nSigmaCoeff_pos 5

/-- $X_{8,2}(it)$ is real for every $t > 0$. -/
public theorem X₈₂_imag_axis_real : ResToImagAxis.Real X₈₂ := by
  intro t ht
  simp only [Function.resToImagAxis, ht, ↓reduceDIte]
  rw [← Complex.conj_eq_iff_im]
  simp only [X₈₂, map_div₀, map_add, map_sub, map_mul, map_pow, map_ofNat,
    E₂_imag_axis_real.conj_apply ht, E₄_imag_axis_real.conj_apply ht,
    E₆_imag_axis_real.conj_apply ht]

/-- `X₁₂,₁` is real on the imaginary axis. -/
private theorem X₁₂₁_imag_axis_real : ResToImagAxis.Real X₁₂₁ := by
  intro t ht
  simp only [Function.resToImagAxis, ht, ↓reduceDIte]
  rw [← Complex.conj_eq_iff_im]
  simp only [X₁₂₁, map_div₀, map_add, map_sub, map_mul, map_pow, map_ofNat,
    E₂_imag_axis_real.conj_apply ht, E₄_imag_axis_real.conj_apply ht,
    E₆_imag_axis_real.conj_apply ht]

/-- The limits of `E₂`, `E₄`, `E₆` at `i∞` combined into a limit of a polynomial in them. -/
private lemma tendsto_E_poly {P : ℂ → ℂ → ℂ → ℂ} (hP : Continuous fun x : ℂ × ℂ × ℂ =>
      P x.1 x.2.1 x.2.2) :
    Tendsto (fun z : ℍ => P (E2 z) (E₄ z) (E₆ z)) atImInfty (𝓝 (P 1 1 1)) := by
  have h := (tendsto_E2_atImInfty.prodMk_nhds ((EisensteinSeries.tendsto_E_atImInfty (k
      := 4)).prodMk_nhds
    (EisensteinSeries.tendsto_E_atImInfty (k := 6))))
  exact (hP.tendsto _).comp h

/-- `X₈,₂ → 0` at `i∞`. -/
private theorem tendsto_X₈₂_atImInfty : Tendsto X₈₂ atImInfty (𝓝 0) := by
  have h := tendsto_E_poly (P := fun a b c => (5 * b ^ 2 + 2 * a * c - 7 * a ^ 2 * b) / 362880)
    (by fun_prop)
  norm_num at h
  exact h

/-- `X₁₂,₁ → 0` at `i∞`. -/
private theorem tendsto_X₁₂₁_atImInfty : Tendsto X₁₂₁ atImInfty (𝓝 0) := by
  have h := tendsto_E_poly (P := fun a b c => b ^ 3 / 798336 + c ^ 2 / 570240 - a * b * c / 332640)
    (by fun_prop)
  norm_num at h
  exact h

/-- $X_{8,2}(it)$ is real and positive for every $t > 0$ (Lee's argument via [Lee, Prop. 3.2]). -/
public theorem X₈₂_pos : ResToImagAxis.Pos X₈₂ := by
  have hD : D X₈₂ = (2 : ℝ) • (X₄₂ * X₆₁) := by
    funext z
    rw [D_X₈₂]
    simp only [Pi.smul_apply, Pi.mul_apply, Complex.real_smul]
    push_cast
    ring
  refine resToImagAxis_pos_of_D_pos X₈₂_mdifferentiable X₈₂_imag_axis_real
    (Function.tendsto_resToImagAxis_atImInfty _ _ tendsto_X₈₂_atImInfty) ?_
  rw [hD]
  exact (X₄₂_pos.mul X₆₁_pos).smul (by norm_num)

/-- $X_{12,1}(it)$ is real and positive for every $t > 0$ (Lee's argument via [Lee, Prop. 3.2]). -/
public theorem X₁₂₁_pos : ResToImagAxis.Pos X₁₂₁ := by
  have hD : D X₁₂₁ = (2 : ℝ) • (X₆₁ * X₈₁) := by
    funext z
    rw [D_X₁₂₁]
    simp only [Pi.smul_apply, Pi.mul_apply, Complex.real_smul]
    push_cast
    ring
  refine resToImagAxis_pos_of_D_pos X₁₂₁_mdifferentiable X₁₂₁_imag_axis_real
    (Function.tendsto_resToImagAxis_atImInfty _ _ tendsto_X₁₂₁_atImInfty) ?_
  rw [hD]
  exact (X₆₁_pos.mul X₈₁_pos).smul (by norm_num)

end

end MathlibExt.Geometry.SpherePacking.Dim24
