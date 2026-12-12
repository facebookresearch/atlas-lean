/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`SpherePacking/ModularForms/FG/L10OverAsymptotics.lean`
(Sphere-Packing-Lean, https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean, at commit
5df95c5124ba691f0d377dbe8a54d6972276b0ef):
Copyright (c) the Sphere-Packing-Lean contributors; the source file carries no copyright line
or author list of its own.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).

Changes made: ported to Lean 4.36 and Mathlib v4.36.0, moved into the `MathlibExt` namespace,
and adapted the statements and proofs to this file and to the current Mathlib API.
-/

module

public import MathlibExt.Geometry.SpherePacking.ModularForms.Dim24.MLDE
import MathlibExt.NumberTheory.ModularForms.ThetaConstants.Basic
import MathlibExt.NumberTheory.ModularForms.ThetaConstants.JacobiIdentity
import MathlibExt.NumberTheory.ModularForms.SlashGenerators.Helpers

/-!
# Leading terms of `F₂₄`, `G₂₄` and `L₁,₀` at `i∞`

With `q = exp(2πiz)` we prove [Lee, proofs of Cor. 6.2 and Prop. 6.5]

* `F₂₄ = 3657830400 q³ + ⋯`,
* `G₂₄ = 7340032 q^{5/2} + ⋯`,
* `L₁,₀ = 13424296093286400 q^{11/2} + ⋯`,

in the form of limits of `F₂₄ / q³`, `G₂₄ / q^{5/2}` and `L₁,₀ / q^{11/2}` at `i∞` (the
leading terms, without explicit remainders), and deduce
that `F₂₄`, `G₂₄` and `L₁,₀` are eventually positive on the imaginary axis.

The leading term of `F₂₄` comes from the decomposition
`F₂₄ = 8047226880 X₄,₂ X₁₂,₁ - 4389396480 X₈,₂ X₈,₁` into extremal forms whose leading terms
`X₄,₂ ~ q`, `X₈,₁ ~ q`, `X₈,₂ ~ q²`, `X₁₂,₁ ~ q²` follow from the `q`-expansions of `E₂`, `E₄`,
`E₆` and `X₄,₂`, `X₆,₁`, `X₈,₁`. The leading term of `G₂₄` comes from `H₂ ~ 16 q^{1/2}`, and that
of `L₁,₀ = (∂₁₄ F₂₄) G₂₄ - F₂₄ (∂₁₄ G₂₄)` from [Lee, (62)].

## Main statements

* `tendsto_F₂₄_div`, `tendsto_G₂₄_div`, `tendsto_L₁₀₂₄_div`: the leading terms.
* `F₂₄_eventuallyPos`, `L₁₀₂₄_eventuallyPos`: eventual positivity on the imaginary axis.
* `eventuallyPos_of_tendsto_div`, `tendsto_pow_mul_resToImagAxis`,
  `tendsto_pow_mul_resToImagAxis_of_q`: general tools turning a limit of `F / exp(cπiz)` at `i∞`
  into eventual positivity and into decay of `tᵏ F(it)`.

## References

* [Lee] S. Lee, *Algebraic proof of modular form inequalities for optimal sphere packings*,
  arXiv:2406.14659, Section 6.
-/

namespace MathlibExt.Geometry.SpherePacking.Dim24
open ModularForm (E₄ E₆)
open Derivative
open EisensteinSeries

open MathlibExt.Discriminant MathlibExt.ImaginaryAxis MathlibExt.Quasimodular
  MathlibExt.SerreDerivative MathlibExt.ThetaConstants

open MathlibExt.QSeries
open UpperHalfPlane hiding I
open Complex Filter Topology

open scoped Real ModularForm Manifold Derivative ArithmeticFunction.sigma

noncomputable section

/-! ### General tools -/

/-- `exp(cπi · it) = exp(-cπt)`. -/
private lemma cexp_mul_I_mul (c t : ℝ) :
    cexp (c * π * I * (I * t)) = (Real.exp (-(c * π * t)) : ℂ) := by
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination (c * π * t : ℂ) * I_sq

/-- For real `c`, `z ↦ exp(cπiz)` is real and positive on the imaginary axis. -/
private theorem cexp_mul_resToImagAxis_pos (c : ℝ) :
    ResToImagAxis.Pos (fun z : ℍ => cexp (c * π * I * z)) := by
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · simp only [Function.resToImagAxis, ht, ↓reduceDIte,
      cexp_mul_I_mul, Complex.ofReal_im]
  · simp only [Function.resToImagAxis, ht, ↓reduceDIte,
      cexp_mul_I_mul, Complex.ofReal_re]
    exact Real.exp_pos _

/-- Let $F, e : \mathbb{H} \to \mathbb{C}$ be such that $F(it)$ is real for every $t > 0$ and
$e(it)$ is real and positive for every $t > 0$, and let $c > 0$ be real. If
$F(z) / e(z) \to c$ as $\operatorname{Im} z \to \infty$, then $F$ is eventually positive on the
imaginary axis: $F(it)$ is real for every $t > 0$, and there is $t_0 > 0$ with
$\operatorname{Re} F(it) > 0$ for all $t \ge t_0$. -/
public theorem eventuallyPos_of_tendsto_div {F e : ℍ → ℂ} (hF : ResToImagAxis.Real F)
    (he : ResToImagAxis.Pos e) {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun z => F z / e z) atImInfty (𝓝 (c : ℂ))) :
    ResToImagAxis.EventuallyPos F := by
  have h' := Function.tendsto_resToImagAxis_atImInfty _ _ h
  have hre := (Complex.continuous_re.tendsto _).comp h'
  rw [Complex.ofReal_re] at hre
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (hre.eventually (lt_mem_nhds hc))
  refine ⟨hF, max t₀ 1, by positivity, fun t ht => ?_⟩
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hq := ht₀ t (le_trans (le_max_left _ _) ht)
  have hdiv : (fun z => F z / e z).resToImagAxis t = F.resToImagAxis t / e.resToImagAxis t := by
    simp [Function.resToImagAxis, htpos]
  simp only [Function.comp_apply] at hq
  rw [hdiv] at hq
  have heim := he.1 t htpos
  have herepos := he.2 t htpos
  have hne : e.resToImagAxis t ≠ 0 := fun h0 => by
    rw [h0, Complex.zero_re] at herepos
    exact lt_irrefl _ herepos
  have hsplit : F.resToImagAxis t =
      e.resToImagAxis t * (F.resToImagAxis t / e.resToImagAxis t) := by
    field_simp
  rw [hsplit, Complex.mul_re, heim, zero_mul, sub_zero]
  exact mul_pos herepos hq

/-- Let $F : \mathbb{H} \to \mathbb{C}$, real $\alpha > 0$ and $L \in \mathbb{C}$. If
$F(z) / e^{\alpha \pi i z} \to L$ as $\operatorname{Im} z \to \infty$, then for every
$k \in \mathbb{N}$, $t^k F(it) \to 0$ as $t \to \infty$. -/
public theorem tendsto_pow_mul_resToImagAxis {F : ℍ → ℂ} {α : ℝ} (hα : 0 < α) {L : ℂ}
    (h : Tendsto (fun z => F z / cexp (α * π * I * z)) atImInfty (𝓝 L)) (k : ℕ) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ k * F.resToImagAxis t) atTop (𝓝 0) := by
  have hg := Function.tendsto_resToImagAxis_atImInfty _ _ h
  have hb : 0 < α * π := mul_pos hα Real.pi_pos
  have hr : Tendsto (fun t : ℝ => t ^ k * Real.exp (-(α * π * t))) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (tendsto_id.const_mul_atTop hb)
    have h2 := h1.const_mul ((α * π)⁻¹ ^ k)
    rw [mul_zero] at h2
    refine h2.congr fun t => ?_
    simp only [Function.comp_apply, id]
    calc (α * π)⁻¹ ^ k * ((α * π * t) ^ k * Real.exp (-(α * π * t)))
        = ((α * π)⁻¹ * (α * π)) ^ k * t ^ k * Real.exp (-(α * π * t)) := by
          rw [mul_pow (α * π) t, mul_pow ((α * π)⁻¹)]
          ring
      _ = t ^ k * Real.exp (-(α * π * t)) := by rw [inv_mul_cancel₀ hb.ne', one_pow, one_mul]
  have hc := ((Complex.continuous_ofReal.tendsto 0).comp hr).mul hg
  rw [Complex.ofReal_zero, zero_mul] at hc
  refine hc.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Function.comp_apply, Function.resToImagAxis, ht,
    ↓reduceDIte, cexp_mul_I_mul]
  have hne : (Real.exp (-(α * π * t)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  push_cast
  field_simp

/-- Let $F : \mathbb{H} \to \mathbb{C}$, a positive integer $m$ and $L \in \mathbb{C}$. If
$F(z) / q^m \to L$ as $\operatorname{Im} z \to \infty$, where $q = e^{2\pi i z}$, then for every
$k \in \mathbb{N}$, $t^k F(it) \to 0$ as $t \to \infty$. -/
public theorem tendsto_pow_mul_resToImagAxis_of_q {F : ℍ → ℂ} {m : ℕ} (hm : 0 < m) {L : ℂ}
    (h : Tendsto (fun z => F z / cexp (2 * π * I * z) ^ m) atImInfty (𝓝 L)) (k : ℕ) :
    Tendsto (fun t : ℝ => (t : ℂ) ^ k * F.resToImagAxis t) atTop (𝓝 0) := by
  refine tendsto_pow_mul_resToImagAxis (α := 2 * m) (by positivity) (h.congr fun z => ?_) k
  rw [← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

/-! ### `q`-expansions to second order -/

/-- `q = exp(2πiz) → 0` at `i∞`. -/
private lemma tendsto_q : Tendsto (fun z : ℍ => cexp (2 * π * I * z)) atImInfty (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : (fun z : ℍ => ‖cexp (2 * π * I * z)‖) = fun z => Real.exp (-(2 * π * z.im)) := by
    funext z
    rw [Complex.norm_exp]
    congr 1
    simp only [Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, UpperHalfPlane.coe_re,
      UpperHalfPlane.coe_im]
    ring
  rw [h]
  exact Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp
      (MathlibExt.SlashGenerators.tendsto_im_atImInfty.const_mul_atTop (by positivity)))

/-- The tail `∑ aₙ₊₁ qⁿ` of a `q`-series. -/
private def eTail (a : ℕ → ℂ) (z : ℍ) : ℂ := qSeries (fun n => a (n + 1)) z

/-- The tail `∑ (n + 2) σₖ(n + 2) qⁿ` of `∑ n σₖ(n) qⁿ`. -/
private def nTail (k : ℕ) (z : ℍ) : ℂ := qSeries (fun n => nSigmaCoeff k (n + 1 + 1)) z

private lemma sigma_two (k : ℕ) : σ k 2 = 1 + 2 ^ k := by
  have h := ArithmeticFunction.sigma_apply_prime_pow (k := k) (i := 1) Nat.prime_two
  simpa [Finset.sum_range_succ] using h

private lemma tendsto_eTail {a : ℕ → ℂ} (ha : IsPolyBounded a) :
    Tendsto (eTail a) atImInfty (𝓝 (a 1)) :=
  ha.shift.tendsto_qSeries

private lemma tendsto_nTail (k : ℕ) :
    Tendsto (nTail k) atImInfty (𝓝 (2 * (1 + 2 ^ k))) := by
  have h : Tendsto (nTail k) atImInfty (𝓝 (nSigmaCoeff k 2)) :=
    (isPolyBounded_nSigmaCoeff k).shift.shift.tendsto_qSeries
  rwa [show nSigmaCoeff k 2 = 2 * (1 + 2 ^ k) by simp [nSigmaCoeff, sigma_two]] at h

private lemma E_expand {a : ℕ → ℂ} (ha : IsPolyBounded a) (h0 : a 0 = 1) (z : ℍ) :
    qSeries a z = 1 + cexp (2 * π * I * z) * eTail a z := by
  rw [ha.qSeries_eq_add, h0]
  rfl

private lemma nSigma_expand (k : ℕ) (z : ℍ) :
    qSeries (nSigmaCoeff k) z = cexp (2 * π * I * z) * (1 + cexp (2 * π * I * z) * nTail k z) := by
  rw [(isPolyBounded_nSigmaCoeff k).qSeries_eq_add,
    (isPolyBounded_nSigmaCoeff k).shift.qSeries_eq_add]
  simp [nSigmaCoeff, nTail]

private lemma E₂_expand (z : ℍ) : E2 z = 1 + cexp (2 * π * I * z) * eTail e₂Coeff z := by
  rw [E₂_eq_qSeries, E_expand isPolyBounded_e₂Coeff (by simp [e₂Coeff])]

private lemma E₄_expand (z : ℍ) : E₄ z = 1 + cexp (2 * π * I * z) * eTail e₄Coeff z := by
  rw [E₄_eq_qSeries, E_expand isPolyBounded_e₄Coeff (by simp [e₄Coeff])]

private lemma E₆_expand (z : ℍ) : E₆ z = 1 + cexp (2 * π * I * z) * eTail e₆Coeff z := by
  rw [E₆_eq_qSeries, E_expand isPolyBounded_e₆Coeff (by simp [e₆Coeff])]

private lemma tendsto_eTail_e₂ : Tendsto (eTail e₂Coeff) atImInfty (𝓝 (-24)) := by
  have h := tendsto_eTail isPolyBounded_e₂Coeff
  rwa [show e₂Coeff 1 = -24 by simp [e₂Coeff]] at h

private lemma tendsto_eTail_e₄ : Tendsto (eTail e₄Coeff) atImInfty (𝓝 240) := by
  have h := tendsto_eTail isPolyBounded_e₄Coeff
  rwa [show e₄Coeff 1 = 240 by simp [e₄Coeff]] at h

private lemma tendsto_eTail_e₆ : Tendsto (eTail e₆Coeff) atImInfty (𝓝 (-504)) := by
  have h := tendsto_eTail isPolyBounded_e₆Coeff
  rwa [show e₆Coeff 1 = -504 by simp [e₆Coeff]] at h

private lemma q_ne_zero (z : ℍ) : cexp (2 * π * I * z) ≠ 0 := Complex.exp_ne_zero _

/-! ### Leading terms of the extremal forms -/

private lemma nSigma_div (k : ℕ) (z : ℍ) :
    qSeries (nSigmaCoeff k) z / cexp (2 * π * I * z) = 1 + cexp (2 * π * I * z) * nTail k z := by
  rw [nSigma_expand]
  field_simp [q_ne_zero z]

private lemma tendsto_nSigma_div (k : ℕ) :
    Tendsto (fun z => qSeries (nSigmaCoeff k) z / cexp (2 * π * I * z)) atImInfty (𝓝 1) := by
  have h := tendsto_const_nhds (x := (1 : ℂ)) |>.add (tendsto_q.mul (tendsto_nTail k))
  rw [zero_mul, add_zero] at h
  exact h.congr fun z => (nSigma_div k z).symm

/-- `X₄,₂ / q → 1` at `i∞`. -/
private theorem tendsto_X₄₂_div :
    Tendsto (fun z => X₄₂ z / cexp (2 * π * I * z)) atImInfty (𝓝 1) :=
  X₄₂_eq_qSeries ▸ tendsto_nSigma_div 1

/-- The extremal form $X_{6,1} = (E_2 E_4 - E_6)/720$ (`X₆₁`) satisfies
$X_{6,1}(z) / e^{2\pi i z} \to 1$ as $\operatorname{Im} z \to \infty$. -/
public theorem tendsto_X₆₁_div :
    Tendsto (fun z => X₆₁ z / cexp (2 * π * I * z)) atImInfty (𝓝 1) :=
  X₆₁_eq_qSeries ▸ tendsto_nSigma_div 3

/-- The extremal form $X_{8,1} = (E_4^2 - E_2 E_6)/1008$ (`X₈₁`) satisfies
$X_{8,1}(z) / e^{2\pi i z} \to 1$ as $\operatorname{Im} z \to \infty$. -/
public theorem tendsto_X₈₁_div :
    Tendsto (fun z => X₈₁ z / cexp (2 * π * I * z)) atImInfty (𝓝 1) :=
  X₈₁_eq_qSeries ▸ tendsto_nSigma_div 5

private lemma X₈₂_div (z : ℍ) : X₈₂ z / cexp (2 * π * I * z) ^ 2 =
    (eTail e₄Coeff z + nTail 1 z - eTail e₂Coeff z - nTail 3 z +
      cexp (2 * π * I * z) * (eTail e₄Coeff z * nTail 1 z - eTail e₂Coeff z * nTail 3 z)) /
        252 := by
  rw [X₈₂_eq, E₄_expand, E₂_expand, X₄₂_eq_qSeries, X₆₁_eq_qSeries, nSigma_expand,
    nSigma_expand]
  field_simp [q_ne_zero z]
  ring

/-- `X₈,₂ / q² → 1` at `i∞`. -/
private theorem tendsto_X₈₂_div :
    Tendsto (fun z => X₈₂ z / cexp (2 * π * I * z) ^ 2) atImInfty (𝓝 1) := by
  have h := ((((tendsto_eTail_e₄.add (tendsto_nTail 1)).sub tendsto_eTail_e₂).sub
    (tendsto_nTail 3)).add (tendsto_q.mul ((tendsto_eTail_e₄.mul (tendsto_nTail 1)).sub
    (tendsto_eTail_e₂.mul (tendsto_nTail 3))))).div_const 252
  convert h.congr (fun z => (X₈₂_div z).symm) using 2
  norm_num

private lemma X₁₂₁_div (z : ℍ) : X₁₂₁ z / cexp (2 * π * I * z) ^ 2 =
    (eTail e₄Coeff z + nTail 5 z - eTail e₆Coeff z - nTail 3 z +
      cexp (2 * π * I * z) * (eTail e₄Coeff z * nTail 5 z - eTail e₆Coeff z * nTail 3 z)) /
        792 := by
  rw [X₁₂₁_eq, E₄_expand, E₆_expand, X₈₁_eq_qSeries, X₆₁_eq_qSeries, nSigma_expand,
    nSigma_expand]
  field_simp [q_ne_zero z]
  ring

/-- `X₁₂,₁ / q² → 1` at `i∞`. -/
private theorem tendsto_X₁₂₁_div :
    Tendsto (fun z => X₁₂₁ z / cexp (2 * π * I * z) ^ 2) atImInfty (𝓝 1) := by
  have h := ((((tendsto_eTail_e₄.add (tendsto_nTail 5)).sub tendsto_eTail_e₆).sub
    (tendsto_nTail 3)).add (tendsto_q.mul ((tendsto_eTail_e₄.mul (tendsto_nTail 5)).sub
    (tendsto_eTail_e₆.mul (tendsto_nTail 3))))).div_const 792
  convert h.congr (fun z => (X₁₂₁_div z).symm) using 2
  norm_num

/-! ### Leading terms of `F₂₄`, `G₂₄` and `L₁,₀` -/

/-- `F₂₄ = 8047226880 X₄,₂ X₁₂,₁ - 4389396480 X₈,₂ X₈,₁`. -/
private theorem F₂₄_eq_extremal (z : ℍ) :
    F₂₄ z = 8047226880 * X₄₂ z * X₁₂₁ z - 4389396480 * X₈₂ z * X₈₁ z := by
  unfold F₂₄ X₄₂ X₁₂₁ X₈₂ X₈₁
  ring

/-- [Lee, proof of Cor. 6.2] The leading term of $F_{24}$ at $i\infty$: with
$q = e^{2\pi i z}$, $F_{24}(z) / q^3 \to 3657830400$ as $\operatorname{Im} z \to \infty$, where
$F_{24} = 49 E_2^2 E_4^3 - 25 E_2^2 E_6^2 - 48 E_2 E_4^2 E_6 - 25 E_4^4 + 49 E_4 E_6^2$
(`F₂₄`). -/
public theorem tendsto_F₂₄_div :
    Tendsto (fun z => F₂₄ z / cexp (2 * π * I * z) ^ 3) atImInfty (𝓝 3657830400) := by
  have h := ((tendsto_X₄₂_div.const_mul 8047226880).mul tendsto_X₁₂₁_div).sub
    ((tendsto_X₈₂_div.const_mul 4389396480).mul tendsto_X₈₁_div)
  convert h.congr (fun z => ?_) using 2
  · norm_num
  · rw [F₂₄_eq_extremal]
    field_simp [q_ne_zero z]

/-- `H₂ / q^{1/2} → 16` at `i∞`, where `q^{1/2} = exp(πiz)`. -/
private theorem tendsto_H₂_div : Tendsto (fun z => H₂ z / cexp (π * I * z)) atImInfty (𝓝 16) := by
  have h := jacobiTheta₂_half_mul_apply_tendsto_atImInfty.pow 4
  rw [show (2 : ℂ) ^ 4 = 16 by norm_num] at h
  refine h.congr fun z => ?_
  have hE : cexp (π * I * z / 4) ^ 4 = cexp (π * I * z) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [H₂, Θ₂_as_jacobiTheta₂, mul_pow, hE, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

/-- [Lee, proof of Prop. 6.5] The leading term of $G_{24}$ at $i\infty$:
$G_{24}(z) / (e^{\pi i z})^5 \to 7340032$ as $\operatorname{Im} z \to \infty$, where
$G_{24} = H_2^5 (2 H_2^2 + 7 H_2 H_4 + 7 H_4^2)$ (`G₂₄`). -/
public theorem tendsto_G₂₄_div :
    Tendsto (fun z => G₂₄ z / cexp (π * I * z) ^ 5) atImInfty (𝓝 7340032) := by
  have h2 := H₂_tendsto_atImInfty
  have h4 := H₄_tendsto_atImInfty
  have h := (tendsto_H₂_div.pow 5).mul ((((h2.pow 2).const_mul 2).add
    ((h2.const_mul 7).mul h4)).add ((h4.pow 2).const_mul 7))
  convert h.congr (fun z => ?_) using 2
  · norm_num
  · unfold G₂₄
    field_simp [Complex.exp_ne_zero]

private lemma tendsto_serreDG₂₄_div :
    Tendsto (fun z => serreDG₂₄ z / cexp (π * I * z) ^ 5) atImInfty
      (𝓝 (7 / 3 * 16 ^ 5 * 4)) := by
  have h2 := H₂_tendsto_atImInfty
  have h4 := H₄_tendsto_atImInfty
  have h := ((tendsto_H₂_div.pow 5).const_mul (7 / 3)).mul (((((h2.pow 3).add
    (((h2.pow 2).const_mul 4).mul h4)).add ((h2.const_mul 6).mul (h4.pow 2))).add
    ((h4.pow 3).const_mul 4)))
  convert h.congr (fun z => ?_) using 2
  · norm_num
  · unfold serreDG₂₄
    field_simp [Complex.exp_ne_zero]

/-- [Lee, proof of Prop. 6.5] The leading term of $L_{1,0}$ at $i\infty$:
$L_{1,0}(z) / \big((e^{2\pi i z})^3 (e^{\pi i z})^5\big) \to 13424296093286400$ as
$\operatorname{Im} z \to \infty$, where $L_{1,0} = (D F_{24})\,G_{24} - F_{24}\,(D G_{24})$
(`L₁₀₂₄`) and $D = \frac{1}{2\pi i}\frac{d}{dz}$. -/
public theorem tendsto_L₁₀₂₄_div :
    Tendsto (fun z => L₁₀₂₄ z / (cexp (2 * π * I * z) ^ 3 * cexp (π * I * z) ^ 5)) atImInfty
      (𝓝 13424296093286400) := by
  have h := (((tendsto_X₆₁_div.const_mul 6706022400).mul tendsto_X₁₂₁_div).mul
    tendsto_G₂₄_div).sub (tendsto_F₂₄_div.mul tendsto_serreDG₂₄_div)
  convert h.congr (fun z => ?_) using 2
  · norm_num
  · rw [L₁₀₂₄_eq, Pi.sub_apply, Pi.mul_apply, Pi.mul_apply, serre_D_F₂₄_apply, serre_D_G₂₄]
    field_simp [q_ne_zero z, Complex.exp_ne_zero]

/-! ### Eventual positivity on the imaginary axis -/

private lemma q_cube_eq (z : ℍ) :
    cexp (2 * π * I * z) ^ 3 = cexp ((6 : ℝ) * π * I * z) := by
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma q_mul_eq (z : ℍ) :
    cexp (2 * π * I * z) ^ 3 * cexp (π * I * z) ^ 5 = cexp ((11 : ℝ) * π * I * z) := by
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- $F_{24}$ (`F₂₄`) is eventually positive on the imaginary axis: $F_{24}(it)$ is real for every
$t > 0$, and there is $t_0 > 0$ with $\operatorname{Re} F_{24}(it) > 0$ for all $t \ge t_0$. -/
public theorem F₂₄_eventuallyPos : ResToImagAxis.EventuallyPos F₂₄ := by
  refine eventuallyPos_of_tendsto_div F₂₄_imag_axis_real (cexp_mul_resToImagAxis_pos 6)
    (c := 3657830400) (by norm_num) ?_
  have h := tendsto_F₂₄_div
  simp only [q_cube_eq] at h
  exact_mod_cast h

/-- The function $\tfrac73 H_2^5 (H_2^3 + 4 H_2^2 H_4 + 6 H_2 H_4^2 + 4 H_4^3)$ (`serreDG₂₄`;
`serre_D_G₂₄` states that it equals the Serre derivative $\partial_{14} G_{24}$) takes a real
value at $it$ for every $t > 0$. -/
public theorem serreDG₂₄_imag_axis_real : ResToImagAxis.Real serreDG₂₄ := by
  intro t ht
  have h2 := H₂_imag_axis_real t ht
  have h4 := H₄_imag_axis_real t ht
  simp only [Function.resToImagAxis, ht, ↓reduceDIte] at h2 h4 ⊢
  have h2' := Complex.conj_eq_iff_im.mpr h2
  have h4' := Complex.conj_eq_iff_im.mpr h4
  rw [← Complex.conj_eq_iff_im]
  simp only [serreDG₂₄, map_add, map_mul, map_pow, map_div₀, map_ofNat, h2', h4']

/-- The function $L_{1,0} = (D F_{24})\,G_{24} - F_{24}\,(D G_{24})$ (`L₁₀₂₄`), where
$D = \frac{1}{2\pi i}\frac{d}{dz}$, takes a real value at $it$ for every $t > 0$. -/
public theorem L₁₀₂₄_imag_axis_real : ResToImagAxis.Real L₁₀₂₄ := by
  intro t ht
  have hX6 := X₆₁_pos.1 t ht
  have hX12 := X₁₂₁_pos.1 t ht
  have hG := G₂₄_imag_axis_real t ht
  have hF := F₂₄_imag_axis_real t ht
  have hS := serreDG₂₄_imag_axis_real t ht
  rw [L₁₀₂₄_eq]
  simp only [Function.resToImagAxis, ht, ↓reduceDIte] at hX6 hX12 hG hF hS ⊢
  change (serreDerivative 14 F₂₄ _ * G₂₄ _ - F₂₄ _ * serreDerivative 14 G₂₄ _).im = 0
  rw [serre_D_F₂₄_apply, serre_D_G₂₄]
  simp only [Complex.sub_im, Complex.mul_im, hX6, hX12, hG, hF, hS, Complex.re_ofNat,
    Complex.im_ofNat]
  ring

/-- The function $L_{1,0} = (D F_{24})\,G_{24} - F_{24}\,(D G_{24})$ (`L₁₀₂₄`), where
$D = \frac{1}{2\pi i}\frac{d}{dz}$, is eventually positive on the imaginary axis: $L_{1,0}(it)$ is
real for every $t > 0$, and there is $t_0 > 0$ with $\operatorname{Re} L_{1,0}(it) > 0$ for all
$t \ge t_0$. -/
public theorem L₁₀₂₄_eventuallyPos : ResToImagAxis.EventuallyPos L₁₀₂₄ := by
  refine eventuallyPos_of_tendsto_div L₁₀₂₄_imag_axis_real (cexp_mul_resToImagAxis_pos 11)
    (c := 13424296093286400) (by norm_num) ?_
  have h := tendsto_L₁₀₂₄_div
  simp only [q_mul_eq] at h
  exact_mod_cast h

end

end MathlibExt.Geometry.SpherePacking.Dim24
