/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Complex.RiemannTheta
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Identities for the Riemann theta function

For `τ` in the Siegel upper half space `𝔖_g`, with `Y = Im τ`, this file proves the elementary
identities of the Riemann theta function `θ(τ, z) = Javanpeykar.riemannTheta z τ` and of its
norm `‖θ‖(τ, z)` used in F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France
140 (2012), 19–49, read in arXiv:0907.1458v2 (§2.1, p. 5, for the definitions; Lemma 5.4 and
the proof of Proposition 5.5, §5.2, pp. 18–19, for the uses).

## Main results

* `Siegel.riemannTheta_add_intCast`, `Siegel.riemannTheta_add_mulVec_intCast`: the
  quasi-periodicity `θ(τ, z + b) = θ(τ, z)` and
  `θ(τ, z + τa) = exp(-iπ ᵗa τ a - 2iπ ᵗa z) θ(τ, z)` for `a, b ∈ ℤ^g`.
* `Siegel.riemannThetaChar_eq_exp_mul_riemannTheta`: `θ_{(m₁, m₂)}(τ, z)` is
  `exp(iπ ᵗm₁ τ m₁ + 2iπ ᵗm₁ (z + m₂)) θ(τ, z + τ m₁ + m₂)`.
* `Siegel.thetaCharNorm_eq_thetaNorm`: `‖θ_{(m₁, m₂)}‖(τ, 0) = ‖θ‖(τ, τ m₁ + m₂)`.
* `Siegel.riemannTheta_add_intCast_and_add_mulVec_intCast`,
  `Siegel.riemannThetaChar_eq_exp_mul_riemannTheta_and_thetaCharNorm_eq_thetaNorm`: the two
  quasi-periodicity identities, and the translate formula with the equality of norms, each in
  one statement.
* `Siegel.thetaNorm_add_lattice`: `‖θ‖(τ, z + τa + b) = ‖θ‖(τ, z)` for `a, b ∈ ℤ^g`.
* `Siegel.tendsto_riemannTheta_two_pow_smul`: `θ(2ⁿ τ, 0) → 1` as `n → ∞`.
* `Siegel.exists_halfChar_eq_inv_smul`, `Siegel.exists_forall_halfChar_le_thetaNorm_sq`: for
  `r > 0` even and `m₁, m₂ ∈ {0, 1/2}^g`, the point `τ m₁ + m₂` is a point `(1/r)(τa + b)` with
  `a, b ∈ ℤ^g` and `‖θ‖(τ, τ m₁ + m₂)² = det(Y)^{1/2} |θ_{(m₁, m₂)}(τ, 0)|²`; so some point
  `e = (1/r)(τa + b)` has `‖θ‖²(τ, e) ≥ det(Y)^{1/2} F(τ)²`, with `F(τ)` the maximum of
  `|θ_{(m₁, m₂)}(τ, 0)|` over the `2^{2g}` half-integral characteristics.
-/

public section

open Complex Matrix Filter Topology
open scoped Real
open Javanpeykar (riemannTheta)

namespace Siegel

variable {g : ℕ}

/-! ### Quasi-periodicity -/

/-- For real vectors `v, w` and a symmetric matrix `τ`, the exponential `Siegel.thetaTerm`, defined
at every real vector, satisfies
`thetaTerm τ (z + τw) v = exp(-iπ ᵗw τ w - 2iπ ᵗw z) · thetaTerm τ z (v + w)`. When `v` and `w`
lie in `ℤ^g`, the two sides are the term of index `v` of the series of `θ(τ, z + τw)` and
`exp(-iπ ᵗw τ w - 2iπ ᵗw z)` times the term of index `v + w` of the series of `θ(τ, z)`. -/
theorem thetaTerm_add_mulVec (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : τ.IsSymm) (z : Fin g → ℂ)
    (v w : Fin g → ℝ) :
    thetaTerm τ (z + τ *ᵥ (ofReal ∘ w)) v =
      cexp (-(π * I * ((ofReal ∘ w) ⬝ᵥ τ *ᵥ (ofReal ∘ w))) -
          2 * π * I * ((ofReal ∘ w) ⬝ᵥ z)) * thetaTerm τ z (v + w) := by
  rw [thetaTerm, thetaTerm, ← Complex.exp_add]
  congr 1
  have hvw : (ofReal ∘ (v + w) : Fin g → ℂ) = ofReal ∘ v + ofReal ∘ w := by
    ext i; simp
  have hsym : (ofReal ∘ w) ⬝ᵥ τ *ᵥ (ofReal ∘ v) = (ofReal ∘ v) ⬝ᵥ τ *ᵥ (ofReal ∘ w) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]
  simp only [hvw, mulVec_add, dotProduct_add, add_dotProduct]
  rw [hsym]
  ring

/-- **Periodicity of the Riemann theta function in the real directions**: `θ(τ, z + b) = θ(τ, z)`
for every `g × g` complex matrix `τ`, `z ∈ ℂ^g` and `b ∈ ℤ^g`; in particular for `τ ∈ 𝔖_g`.
Outside `𝔖_g` this uses the convention of `Javanpeykar.riemannTheta`, a sum that is `0` when
the series does not converge (at `g = 1`, `τ = z = 0`, every term is `1`), so it is not the
classical analytic statement there.

Source: F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012),
19–49, read in arXiv:0907.1458v2, §2.1, p. 5 (the series). -/
theorem riemannTheta_add_intCast (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (b : Fin g → ℤ) : riemannTheta (z + fun i ↦ (b i : ℂ)) τ = riemannTheta z τ := by
  simp only [riemannTheta_eq_tsum_thetaTerm]
  refine tsum_congr fun n ↦ ?_
  rw [thetaTerm, thetaTerm, dotProduct_add, mul_add, ← add_assoc, Complex.exp_add]
  have hb : (ofReal ∘ fun i ↦ (n i : ℝ)) ⬝ᵥ (fun i ↦ (b i : ℂ)) = ((∑ i, n i * b i : ℤ) : ℂ) := by
    simp [dotProduct]
  have h1 : cexp (2 * π * I * ((∑ i, n i * b i : ℤ) : ℂ)) = 1 := by
    rw [mul_comm]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [hb, h1, mul_one]

/-- **Quasi-periodicity of the Riemann theta function**: for `τ ∈ 𝔖_g`, `z ∈ ℂ^g` and
`a ∈ ℤ^g`, `θ(τ, z + τa) = exp(-iπ ᵗa τ a - 2iπ ᵗa z) θ(τ, z)`. The series is reindexed by
`n ↦ n + a`, using that `τ` is symmetric.

Source: F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012),
19–49, read in arXiv:0907.1458v2, §2.1, p. 5 (the series). -/
theorem riemannTheta_add_mulVec_intCast {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) (z : Fin g → ℂ) (a : Fin g → ℤ) :
    riemannTheta (z + τ *ᵥ fun i ↦ (a i : ℂ)) τ =
      cexp (-(π * I * ((fun i ↦ (a i : ℂ)) ⬝ᵥ τ *ᵥ fun i ↦ (a i : ℂ))) -
          2 * π * I * ((fun i ↦ (a i : ℂ)) ⬝ᵥ z)) * riemannTheta z τ := by
  have ha : (fun i ↦ (a i : ℂ)) = ofReal ∘ fun i ↦ (a i : ℝ) := funext fun i ↦ by simp
  rw [ha]
  simp only [riemannTheta_eq_tsum_thetaTerm]
  simp_rw [thetaTerm_add_mulVec τ hτ.1]
  rw [tsum_mul_left]
  congr 1
  rw [← (Equiv.addRight a).tsum_eq (fun n : Fin g → ℤ ↦ thetaTerm τ z fun i ↦ (n i : ℝ))]
  refine tsum_congr fun n ↦ ?_
  congr 1
  ext i
  simp

/-! ### Theta functions with characteristics as translates -/

/-- **A theta function with characteristic is a translate of the Riemann theta function**: for
`τ ∈ 𝔖_g`, `m₁, m₂ ∈ ℝ^g` and `z ∈ ℂ^g`,
`θ_{(m₁, m₂)}(τ, z) = exp(iπ ᵗm₁ τ m₁ + 2iπ ᵗm₁ (z + m₂)) θ(τ, z + τ m₁ + m₂)`.

Source: F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012),
19–49, read in arXiv:0907.1458v2, §2.1, p. 5 (the definitions), used in the proof of
Proposition 5.5, p. 19. -/
theorem riemannThetaChar_eq_exp_mul_riemannTheta {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) (m₁ m₂ : Fin g → ℝ) (z : Fin g → ℂ) :
    riemannThetaChar m₁ m₂ τ z =
      cexp (π * I * ((ofReal ∘ m₁) ⬝ᵥ τ *ᵥ (ofReal ∘ m₁)) +
          2 * π * I * ((ofReal ∘ m₁) ⬝ᵥ (z + ofReal ∘ m₂))) *
        riemannTheta (z + τ *ᵥ (ofReal ∘ m₁) + ofReal ∘ m₂) τ := by
  unfold riemannThetaChar
  simp only [riemannTheta_eq_tsum_thetaTerm]
  simp_rw [thetaTerm_add_char τ hτ.1 z m₁ m₂]
  exact tsum_mul_left

/-- For a real matrix `Y` with `det Y ≠ 0` and `v ∈ ℝ^g`, `ᵗ(Y v) Y⁻¹ (Y v) = ᵗv Y v`. -/
private theorem dotProduct_inv_mulVec_mulVec {Y : Matrix (Fin g) (Fin g) ℝ} (hY : Y.det ≠ 0)
    (v : Fin g → ℝ) : (Y *ᵥ v) ⬝ᵥ Y⁻¹ *ᵥ (Y *ᵥ v) = v ⬝ᵥ Y *ᵥ v := by
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hY), one_mulVec, dotProduct_comm]

/-- `Im(τ v + w) = (Im τ) v` for real vectors `v, w`. -/
private theorem im_comp_mulVec_add (τ : Matrix (Fin g) (Fin g) ℂ) (v w : Fin g → ℝ) :
    im ∘ (τ *ᵥ (ofReal ∘ v) + ofReal ∘ w) = τ.map im *ᵥ v := by
  ext i
  simp [mulVec, dotProduct, im_sum]

/-- **The norm of a theta constant with characteristic is a value of the norm of $\theta$**: for
$\tau \in \mathfrak S_g$ and $m_1, m_2 \in \mathbb R^g$,
$\|\theta_{(m_1, m_2)}\|(\tau, 0) = \|\theta\|(\tau, \tau m_1 + m_2)$. With
$Y = \operatorname{Im} \tau$, $\operatorname{Im}(\tau m_1 + m_2) = Y m_1$ and
${}^t (Y m_1) Y^{-1} (Y m_1) = {}^t m_1 Y m_1$, as $Y$ is positive definite, hence invertible.

Source: F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012),
19–49, read in arXiv:0907.1458v2, §2.1, p. 5 (the norms), used in the proof of Proposition 5.5,
p. 19. -/
theorem thetaCharNorm_eq_thetaNorm {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) (m₁ m₂ : Fin g → ℝ) :
    thetaCharNorm m₁ m₂ τ = thetaNorm τ (τ *ᵥ (ofReal ∘ m₁) + ofReal ∘ m₂) := by
  have he : cexp (π * I * ((ofReal ∘ m₁) ⬝ᵥ τ *ᵥ (ofReal ∘ m₁)) +
      2 * π * I * ((ofReal ∘ m₁) ⬝ᵥ (0 + ofReal ∘ m₂))) = thetaTerm τ (0 + ofReal ∘ m₂) m₁ :=
    rfl
  have him0 : im ∘ (0 + ofReal ∘ m₂ : Fin g → ℂ) = 0 := by
    ext i; simp
  rw [thetaCharNorm, thetaNorm, riemannThetaChar_eq_exp_mul_riemannTheta hτ, he, norm_mul,
    norm_thetaTerm, him0, im_comp_mulVec_add,
    dotProduct_inv_mulVec_mulVec hτ.2.det_pos.ne', zero_add]
  simp only [dotProduct_zero, mul_zero, sub_zero]
  ring

/-! ### Lattice invariance of the norm -/

/-- **The norm of the theta function is invariant under the lattice
$\mathbb Z^g + \tau \mathbb Z^g$**: for $\tau \in \mathfrak S_g$, $z \in \mathbb C^g$ and
$a, b \in \mathbb Z^g$, $\|\theta\|(\tau, z + \tau a + b) = \|\theta\|(\tau, z)$.

Source: F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012),
19–49, read in arXiv:0907.1458v2, §2.1, p. 5 (the norm); Lemma 5.4, p. 18, uses it. -/
theorem thetaNorm_add_lattice {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ upperHalfSpace g)
    (z : Fin g → ℂ) (a b : Fin g → ℤ) :
    thetaNorm τ (z + τ *ᵥ (fun i ↦ (a i : ℂ)) + fun i ↦ (b i : ℂ)) = thetaNorm τ z := by
  set Y := τ.map im with hYdef
  set a' : Fin g → ℝ := fun i ↦ (a i : ℝ)
  have ha : (fun i ↦ (a i : ℂ)) = ofReal ∘ a' := funext fun i ↦ by simp [a']
  have hYt : Yᵀ = Y := by rw [hYdef, ← transpose_map, hτ.1.eq]
  have hdet : IsUnit Y.det := isUnit_iff_ne_zero.mpr hτ.2.det_pos.ne'
  have him : im ∘ (z + τ *ᵥ (fun i ↦ (a i : ℂ)) + fun i ↦ (b i : ℂ)) = im ∘ z + Y *ᵥ a' := by
    ext i
    simp [Y, a', mulVec, dotProduct, im_sum]
  have hre : (-(π * I * ((ofReal ∘ a') ⬝ᵥ τ *ᵥ (ofReal ∘ a'))) -
      2 * π * I * ((ofReal ∘ a') ⬝ᵥ z)).re =
      π * (a' ⬝ᵥ Y *ᵥ a') + 2 * π * (a' ⬝ᵥ (im ∘ z)) := by
    have h1 : ((ofReal ∘ a') ⬝ᵥ τ *ᵥ (ofReal ∘ a')).im = a' ⬝ᵥ Y *ᵥ a' :=
      Javanpeykar.im_dotProduct_mulVec_ofReal τ a'
    have h2 : ((ofReal ∘ a') ⬝ᵥ z).im = a' ⬝ᵥ (im ∘ z) := Javanpeykar.im_dotProduct_ofReal a' z
    simp only [sub_re, neg_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, re_ofNat,
      im_ofNat] at h1 h2 ⊢
    rw [h1, h2]
    ring
  have hq : (im ∘ z + Y *ᵥ a') ⬝ᵥ Y⁻¹ *ᵥ (im ∘ z + Y *ᵥ a') =
      (im ∘ z) ⬝ᵥ Y⁻¹ *ᵥ (im ∘ z) + 2 * (a' ⬝ᵥ (im ∘ z)) + a' ⬝ᵥ Y *ᵥ a' := by
    have hinv : Y⁻¹ *ᵥ (Y *ᵥ a') = a' := by
      rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
    have hcross : (Y *ᵥ a') ⬝ᵥ Y⁻¹ *ᵥ (im ∘ z) = a' ⬝ᵥ (im ∘ z) := by
      rw [← vecMul_transpose, hYt, ← dotProduct_mulVec, mulVec_mulVec, mul_nonsing_inv _ hdet,
        one_mulVec]
    rw [mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, hinv, hcross,
      dotProduct_comm (im ∘ z) a', dotProduct_comm (Y *ᵥ a') a']
    ring
  rw [thetaNorm, thetaNorm, riemannTheta_add_intCast, riemannTheta_add_mulVec_intCast hτ,
    norm_mul, norm_exp, ← hYdef, him, hq, ha, hre,
    show -π * ((im ∘ z) ⬝ᵥ Y⁻¹ *ᵥ (im ∘ z) + 2 * (a' ⬝ᵥ (im ∘ z)) + a' ⬝ᵥ Y *ᵥ a') =
      -π * ((im ∘ z) ⬝ᵥ Y⁻¹ *ᵥ (im ∘ z)) +
        -(π * (a' ⬝ᵥ Y *ᵥ a') + 2 * π * (a' ⬝ᵥ (im ∘ z))) by ring,
    Real.exp_add, Real.exp_neg]
  have := (Real.exp_pos (π * (a' ⬝ᵥ Y *ᵥ a') + 2 * π * (a' ⬝ᵥ (im ∘ z)))).ne'
  field_simp

/-! ### The limit under doubling -/

/-- For `c > 0` and `τ ∈ 𝔖_g`, `c τ ∈ 𝔖_g`. -/
theorem smul_mem_upperHalfSpace {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ upperHalfSpace g)
    {c : ℝ} (hc : 0 < c) : c • τ ∈ upperHalfSpace g := by
  refine ⟨hτ.1.smul c, ?_⟩
  have : (c • τ).map im = c • τ.map im := by
    ext i j
    simp
  rw [this]
  exact hτ.2.smul hc

/-- **The theta constant tends to $1$ under doubling**: for $\tau \in \mathfrak S_g$,
$\theta(2^n \tau, 0) \to 1$ as $n \to \infty$. Each term of index $k \ne 0$ has absolute value
$\exp(-\pi 2^n {}^t k Y k) \to 0$, and the terms are dominated by those of $\theta(\tau, 0)$.

Source: F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012),
19–49, read in arXiv:0907.1458v2, proof of Proposition 5.5, p. 19. -/
theorem tendsto_riemannTheta_two_pow_smul {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) :
    Tendsto (fun n : ℕ ↦ riemannTheta 0 ((2 : ℝ) ^ n • τ)) atTop (𝓝 1) := by
  classical
  set q : (Fin g → ℤ) → ℝ := fun k ↦ (fun i ↦ (k i : ℝ)) ⬝ᵥ τ.map im *ᵥ fun i ↦ (k i : ℝ)
  have hq0 : ∀ k, 0 ≤ q k := fun k ↦ by
    rcases eq_or_ne (fun i ↦ (k i : ℝ)) 0 with h | h
    · simp only [q, h, zero_dotProduct, le_refl]
    · simpa using (hτ.2.dotProduct_mulVec_pos h).le
  have hqpos : ∀ k, k ≠ 0 → 0 < q k := fun k hk ↦ by
    have h : (fun i ↦ (k i : ℝ)) ≠ 0 := fun h ↦ hk (funext fun i ↦ by
      simpa using congrFun h i)
    simpa using hτ.2.dotProduct_mulVec_pos h
  have hnorm : ∀ (c : ℝ) (k : Fin g → ℤ),
      ‖thetaTerm (c • τ) 0 fun i ↦ (k i : ℝ)‖ = Real.exp (-π * (c * q k)) := fun c k ↦ by
    have : (c • τ).map im = c • τ.map im := by
      ext i j
      simp
    rw [norm_thetaTerm, this, smul_mulVec, dotProduct_smul]
    simp [q]
  have hlim : Tendsto (fun n : ℕ ↦ ∑' k : Fin g → ℤ,
      thetaTerm ((2 : ℝ) ^ n • τ) 0 fun i ↦ (k i : ℝ)) atTop
      (𝓝 (∑' k : Fin g → ℤ, if k = 0 then 1 else 0)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun k ↦ Real.exp (-π * q k))
      ?_ (fun k ↦ ?_) (Eventually.of_forall fun n k ↦ ?_)
    · have hs : Summable fun k : Fin g → ℤ ↦ ‖thetaTerm τ 0 fun i ↦ (k i : ℝ)‖ :=
        Javanpeykar.summable_norm_riemannTheta_term τ hτ.2 0
      refine hs.congr fun k ↦ ?_
      rw [← one_smul ℝ τ, hnorm, one_mul]
    · split_ifs with hk
      · subst hk
        simp [thetaTerm, Function.comp_def]
      · rw [tendsto_zero_iff_norm_tendsto_zero]
        simp_rw [hnorm]
        refine Real.tendsto_exp_atBot.comp ?_
        have h2 := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).atTop_mul_const
          (hqpos k hk)
        have h3 := h2.const_mul_atTop Real.pi_pos
        simpa [neg_mul, mul_assoc] using h3
    · rw [hnorm]
      refine Real.exp_le_exp.mpr ?_
      have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
      nlinarith [hq0 k, Real.pi_pos, mul_le_mul_of_nonneg_right h1 (hq0 k)]
  rw [tsum_ite_eq] at hlim
  exact hlim

/-! ### Reduction to half-integral characteristics -/

/-- For `r > 0` even and `x ∈ {0, 1/2}`, `x = c / r` for some integer `0 ≤ c < r`. -/
private theorem exists_intCast_div_of_half {r : ℕ} (hr : Even r) (hr0 : 0 < r) {x : ℝ}
    (hx : x = 0 ∨ x = 1 / 2) : ∃ c : ℤ, (0 ≤ c ∧ c < r) ∧ (1 / r : ℂ) * c = x := by
  rcases hx with rfl | rfl
  · exact ⟨0, ⟨le_rfl, by exact_mod_cast hr0⟩, by simp⟩
  · obtain ⟨k, rfl⟩ := hr
    have hk : (k : ℂ) ≠ 0 := by
      norm_cast
      omega
    refine ⟨k, ⟨by positivity, by push_cast; omega⟩, ?_⟩
    push_cast
    field_simp
    ring

/-- **Half-integral characteristics give $r$-torsion points.** Let $\tau \in \mathfrak S_g$, let
$r > 0$ be even and let $m_1, m_2 \in \{0, 1/2\}^g$. Then $\tau m_1 + m_2 = (1/r)(\tau a + b)$ for
some $a, b \in \mathbb Z^g$ with all entries in $[0, r)$, and $\|\theta\|(\tau, \tau m_1 + m_2)^2 =
\det(\operatorname{Im} \tau)^{1/2} |\theta_{(m_1, m_2)}(\tau, 0)|^2$.

Source: F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012),
19–49, read in arXiv:0907.1458v2, proof of Proposition 5.5, p. 19. -/
theorem exists_halfChar_eq_inv_smul {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ upperHalfSpace g)
    {r : ℕ} (hr : Even r) (hr0 : 0 < r) {m₁ m₂ : Fin g → ℝ} (hm₁ : ∀ i, m₁ i = 0 ∨ m₁ i = 1 / 2)
    (hm₂ : ∀ i, m₂ i = 0 ∨ m₂ i = 1 / 2) :
    ∃ a b : Fin g → ℤ, (∀ i, 0 ≤ a i ∧ a i < r) ∧ (∀ i, 0 ≤ b i ∧ b i < r) ∧
      τ *ᵥ (ofReal ∘ m₁) + ofReal ∘ m₂ =
        (1 / r : ℂ) • (τ *ᵥ (fun i ↦ (a i : ℂ)) + fun i ↦ (b i : ℂ)) ∧
      thetaNorm τ (τ *ᵥ (ofReal ∘ m₁) + ofReal ∘ m₂) ^ 2 =
        (τ.map im).det ^ (1 / 2 : ℝ) * ‖riemannThetaChar m₁ m₂ τ 0‖ ^ 2 := by
  choose a ha hae using fun i ↦ exists_intCast_div_of_half hr hr0 (hm₁ i)
  choose b hb hbe using fun i ↦ exists_intCast_div_of_half hr hr0 (hm₂ i)
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · have h1 : (1 / r : ℂ) • (fun i ↦ (a i : ℂ)) = ofReal ∘ m₁ := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      exact hae i
    have h2 : (1 / r : ℂ) • (fun i ↦ (b i : ℂ)) = ofReal ∘ m₂ := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply]
      exact hbe i
    rw [smul_add, ← mulVec_smul, h1, h2]
  · rw [← thetaCharNorm_eq_thetaNorm hτ, thetaCharNorm, mul_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul hτ.2.det_pos.le]
    norm_num

/-- **Reduction to half-integral characteristics.** Let `τ ∈ 𝔖_g` and let `r > 0` be even.
There are `a, b ∈ ℤ^g`, with all entries in `[0, r)`, such that
`det(Im τ)^{1/2} |θ_{(m₁, m₂)}(τ, 0)|² ≤ ‖θ‖(τ, (1/r)(τa + b))²` for all `2^{2g}`
characteristics `m₁, m₂ ∈ {0, 1/2}^g`. This is the inequality
`max_{e ∈ Z_r(τ)} ‖θ‖²(τ, e) ≥ (det Im τ)^{1/2} F(τ)²`, with
`F(τ) = max_{(m₁, m₂) ∈ {0, 1/2}^{2g}} |θ_{(m₁, m₂)}(τ, 0)|`, in the form: a single point
`e = (1/r)(τa + b)` has `‖θ‖²(τ, e) ≥ (det Im τ)^{1/2} |θ_{(m₁, m₂)}(τ, 0)|²` for every
half-integral characteristic. Here `Z_r(τ) = (1/r)(ℤ^g + τℤ^g) / (ℤ^g + τℤ^g)`, on which
`‖θ‖(τ, ·)` is well defined by `Siegel.thetaNorm_add_lattice`; the points `(1/r)(τa + b)` with
the entries of `a, b` in `[0, r)` represent its classes.

Source: F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012),
19–49, read in arXiv:0907.1458v2, proof of Proposition 5.5, p. 19, where the maximum is
printed over `(m₁, m₁)`. -/
theorem exists_forall_halfChar_le_thetaNorm_sq {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) {r : ℕ} (hr : Even r) (hr0 : 0 < r) :
    ∃ a b : Fin g → ℤ, (∀ i, 0 ≤ a i ∧ a i < r) ∧ (∀ i, 0 ≤ b i ∧ b i < r) ∧
      ∀ m₁ m₂ : Fin g → ℝ, (∀ i, m₁ i = 0 ∨ m₁ i = 1 / 2) → (∀ i, m₂ i = 0 ∨ m₂ i = 1 / 2) →
        (τ.map im).det ^ (1 / 2 : ℝ) * ‖riemannThetaChar m₁ m₂ τ 0‖ ^ 2 ≤
          thetaNorm τ ((1 / r : ℂ) • (τ *ᵥ (fun i ↦ (a i : ℂ)) + fun i ↦ (b i : ℂ))) ^ 2 := by
  classical
  -- The half-integral characteristics, as the image of `{0, 1}^g × {0, 1}^g`.
  let half : (Fin g → Fin 2) → Fin g → ℝ := fun c i ↦ ((c i : ℕ) : ℝ) / 2
  have hhalf : ∀ c i, half c i = 0 ∨ half c i = 1 / 2 := fun c i ↦ by
    rcases Fin.exists_fin_two.mp ⟨c i, rfl⟩ with h | h <;> simp [half, h]
  have hmem : ∀ m : Fin g → ℝ, (∀ i, m i = 0 ∨ m i = 1 / 2) → ∃ c, half c = m := fun m hm ↦ by
    refine ⟨fun i ↦ if m i = 0 then 0 else 1, funext fun i ↦ ?_⟩
    rcases hm i with h | h <;> simp [half, h]
  obtain ⟨c, -, hc⟩ := (Finset.univ : Finset ((Fin g → Fin 2) × (Fin g → Fin 2))).exists_max_image
    (fun c ↦ ‖riemannThetaChar (half c.1) (half c.2) τ 0‖) Finset.univ_nonempty
  obtain ⟨a, b, ha, hb, he, hnorm⟩ :=
    exists_halfChar_eq_inv_smul hτ hr hr0 (hhalf c.1) (hhalf c.2)
  refine ⟨a, b, ha, hb, fun m₁ m₂ hm₁ hm₂ ↦ ?_⟩
  obtain ⟨c₁, rfl⟩ := hmem m₁ hm₁
  obtain ⟨c₂, rfl⟩ := hmem m₂ hm₂
  rw [← he, hnorm]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hc (c₁, c₂) (Finset.mem_univ _)) 2)
    (Real.rpow_nonneg hτ.2.det_pos.le _)

/-! ### Combined statements -/

/-- **Quasi-periodicity of the Riemann theta function.** Let `τ` be a point of the Siegel upper
half space `𝔖_g` and `z ∈ ℂ^g`. For all `a, b ∈ ℤ^g`,
`θ(τ, z + b) = θ(τ, z)` and `θ(τ, z + τa) = exp(-iπ ᵗa τ a - 2iπ ᵗa z) θ(τ, z)`.

Source: F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012),
19–49, read in arXiv:0907.1458v2, §2.1, p. 5 (the series). -/
theorem riemannTheta_add_intCast_and_add_mulVec_intCast {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ ∈ upperHalfSpace g) (z : Fin g → ℂ) (a b : Fin g → ℤ) :
    riemannTheta (z + fun i ↦ (b i : ℂ)) τ = riemannTheta z τ ∧
      riemannTheta (z + τ *ᵥ fun i ↦ (a i : ℂ)) τ =
        cexp (-(π * I * ((fun i ↦ (a i : ℂ)) ⬝ᵥ τ *ᵥ fun i ↦ (a i : ℂ))) -
          2 * π * I * ((fun i ↦ (a i : ℂ)) ⬝ᵥ z)) * riemannTheta z τ :=
  ⟨riemannTheta_add_intCast τ z b, riemannTheta_add_mulVec_intCast hτ z a⟩

/-- **Theta functions with characteristics as translates.** Let `τ = X + iY` be a point of the
Siegel upper half space `𝔖_g`, `z ∈ ℂ^g` and `m₁, m₂ ∈ ℝ^g`. Then the theta function with
characteristic `(m₁, m₂)` is a translate of `θ`:
`θ_{(m₁, m₂)}(τ, z) = exp(iπ ᵗm₁ τ m₁ + 2iπ ᵗm₁ (z + m₂)) θ(τ, z + τ m₁ + m₂)`, and the norms
agree: `‖θ_{(m₁, m₂)}‖(τ, 0) = ‖θ‖(τ, τ m₁ + m₂)`.

Source: F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012),
19–49, read in arXiv:0907.1458v2, §2.1, p. 5 (the series and the norms), used in the proof of
Proposition 5.5, p. 19. -/
theorem riemannThetaChar_eq_exp_mul_riemannTheta_and_thetaCharNorm_eq_thetaNorm
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ upperHalfSpace g) (z : Fin g → ℂ)
    (m₁ m₂ : Fin g → ℝ) :
    riemannThetaChar m₁ m₂ τ z =
        cexp (π * I * ((ofReal ∘ m₁) ⬝ᵥ τ *ᵥ (ofReal ∘ m₁)) +
            2 * π * I * ((ofReal ∘ m₁) ⬝ᵥ (z + ofReal ∘ m₂))) *
          riemannTheta (z + τ *ᵥ (ofReal ∘ m₁) + ofReal ∘ m₂) τ ∧
      thetaCharNorm m₁ m₂ τ = thetaNorm τ (τ *ᵥ (ofReal ∘ m₁) + ofReal ∘ m₂) :=
  ⟨riemannThetaChar_eq_exp_mul_riemannTheta hτ m₁ m₂ z, thetaCharNorm_eq_thetaNorm hτ m₁ m₂⟩

end Siegel
