/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Martingale.BurkholderConformal
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace MathlibExt.Probability.Martingale.BurkholderConformal

/-!
# The Bañuelos–Janakiraman inequality on `ℂ × ℂ`

Lift of `conformalForm_nonpos` from the radial variables to complex points. For `x, y : ℂ`
nonzero, the Hessian of `U(x, y) = Φ(|x|, |y|)` along an increment `(H, K)` is

`Φ_aa h₁² + (Φ_a/a) h₂² + 2 Φ_ab h₁ k₁ + Φ_bb k₁² + (Φ_b/b) k₂²`

with `h₁ + i h₂ = H x̄ / |x|` and `k₁ + i k₂ = K ȳ / |y|` (the radial and angular parts of the
increments). This is `hessForm`; `hasDerivAt_deriv_lineU` checks that it is the second
derivative of `t ↦ U(x + tH, y + tK)` at `0`.

## Main results

* `sum_hessForm_eq`: a weighted average of `hessForm` over increments with `∑ w K² = 0` (the
  `y`-part is conformal) is `conformalForm` of the averaged second moments.
* `sum_hessForm_nonpos`: for `p ≥ 2`, nonnegative weights, `∑ w K² = 0` and
  `p ∑ w |K|² ≤ 2(p - 1) ∑ w |H|²`, the averaged form is nonpositive.
* `sum_hessForm_step_nonpos`: the discrete step of the conformal scheme,
  `H = αε + βε² + δε̄`, `K = κ α ε̄` with `ε ∈ {1, i, -1, -i}`, satisfies the hypotheses as soon as
  `p |κ|² ≤ 2(p - 1)`; so the expected Hessian of `U` along the step is nonpositive.
-/

open Complex ComplexConjugate

/-- Radial part of the increment `H` at `x`. -/
noncomputable def radPart (x H : ℂ) : ℝ := (H * conj x).re / ‖x‖

/-- Angular part of the increment `H` at `x`. -/
noncomputable def angPart (x H : ℂ) : ℝ := (H * conj x).im / ‖x‖

/-- The Hessian of `U(x, y) = Φ(|x|, |y|)` along `(H, K)`, at `x ≠ 0 ≠ y`. -/
noncomputable def hessForm (p : ℝ) (x y H K : ℂ) : ℝ :=
  bjΦaa p ‖x‖ ‖y‖ * radPart x H ^ 2 + bjΦa1 p ‖x‖ ‖y‖ * angPart x H ^ 2
    + 2 * bjΦab p ‖x‖ ‖y‖ * (radPart x H * radPart y K)
    + bjΦbb p ‖x‖ ‖y‖ * radPart y K ^ 2 + bjΦb p ‖x‖ ‖y‖ / ‖y‖ * angPart y K ^ 2

lemma radPart_sq_add_angPart_sq {x : ℂ} (hx : x ≠ 0) (H : ℂ) :
    radPart x H ^ 2 + angPart x H ^ 2 = ‖H‖ ^ 2 := by
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h : (H * conj x).re ^ 2 + (H * conj x).im ^ 2 = ‖H‖ ^ 2 * ‖x‖ ^ 2 := by
    have e : ‖H * conj x‖ ^ 2 = ‖H‖ ^ 2 * ‖x‖ ^ 2 := by rw [norm_mul, norm_conj]; ring
    rw [Complex.sq_norm, Complex.normSq_apply] at e
    linear_combination e
  unfold radPart angPart
  field_simp
  linarith [h]

lemma radPart_sq_sub_angPart_sq {x : ℂ} (hx : x ≠ 0) (K : ℂ) :
    radPart x K ^ 2 - angPart x K ^ 2 = (conj x ^ 2 * K ^ 2).re / ‖x‖ ^ 2 := by
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have h : conj x ^ 2 * K ^ 2 = (K * conj x) ^ 2 := by ring
  rw [h]
  unfold radPart angPart
  field_simp
  simp [sq, Complex.mul_re]
  ring

/-- Conformality of the `y`-increments makes their radial and angular second moments equal. -/
lemma sum_angPart_sq_eq {ι : Type*} (s : Finset ι) (w : ι → ℝ) (K : ι → ℂ) {y : ℂ} (hy : y ≠ 0)
    (hK : ∑ i ∈ s, (w i : ℂ) * K i ^ 2 = 0) :
    ∑ i ∈ s, w i * angPart y (K i) ^ 2 = ∑ i ∈ s, w i * radPart y (K i) ^ 2 := by
  have h1 : ∑ i ∈ s, w i * (radPart y (K i) ^ 2 - angPart y (K i) ^ 2) = 0 := by
    simp_rw [radPart_sq_sub_angPart_sq hy]
    have : ∑ i ∈ s, w i * ((conj y ^ 2 * K i ^ 2).re / ‖y‖ ^ 2) =
        (conj y ^ 2 * ∑ i ∈ s, (w i : ℂ) * K i ^ 2).re / ‖y‖ ^ 2 := by
      rw [Finset.mul_sum, Complex.re_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show conj y ^ 2 * ((w i : ℂ) * K i ^ 2) = (w i : ℂ) * (conj y ^ 2 * K i ^ 2) by ring,
        Complex.re_ofReal_mul]
      ring
    rw [this, hK]
    simp
  simp only [mul_sub, Finset.sum_sub_distrib] at h1
  linarith

/-- Averages of `hessForm` along increments whose `y`-part is conformal are `conformalForm`. -/
theorem sum_hessForm_eq {ι : Type*} (s : Finset ι) (w : ι → ℝ) (H K : ι → ℂ) (p : ℝ)
    {x y : ℂ} (hy : y ≠ 0) (hK : ∑ i ∈ s, (w i : ℂ) * K i ^ 2 = 0) :
    ∑ i ∈ s, w i * hessForm p x y (H i) (K i) =
      conformalForm p ‖x‖ ‖y‖ (∑ i ∈ s, w i * radPart x (H i) ^ 2)
        (∑ i ∈ s, w i * angPart x (H i) ^ 2)
        (∑ i ∈ s, w i * (radPart x (H i) * radPart y (K i)))
        (∑ i ∈ s, w i * radPart y (K i) ^ 2) := by
  set a := ‖x‖
  set b := ‖y‖
  calc ∑ i ∈ s, w i * hessForm p x y (H i) (K i)
      = bjΦaa p a b * ∑ i ∈ s, w i * radPart x (H i) ^ 2
        + bjΦa1 p a b * ∑ i ∈ s, w i * angPart x (H i) ^ 2
        + 2 * bjΦab p a b * ∑ i ∈ s, w i * (radPart x (H i) * radPart y (K i))
        + bjΦbb p a b * ∑ i ∈ s, w i * radPart y (K i) ^ 2
        + bjΦb p a b / b * ∑ i ∈ s, w i * angPart y (K i) ^ 2 := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by unfold hessForm; ring
    _ = _ := by rw [sum_angPart_sq_eq s w K hy hK]; unfold conformalForm; ring

/-- **Bañuelos–Janakiraman on `ℂ × ℂ`.** For `p ≥ 2` and an average (nonnegative weights) of
increments `(H, K)` at `x ≠ 0 ≠ y` with `K` conformal (`∑ w K² = 0`) and
`p ∑ w |K|² ≤ 2(p - 1) ∑ w |H|²`, the averaged Hessian of `U` is nonpositive. -/
theorem sum_hessForm_nonpos {ι : Type*} (s : Finset ι) (w : ι → ℝ) (H K : ι → ℂ) {p : ℝ}
    {x y : ℂ} (hp : 2 ≤ p) (hx : x ≠ 0) (hy : y ≠ 0) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hK : ∑ i ∈ s, (w i : ℂ) * K i ^ 2 = 0)
    (hsub : p * ∑ i ∈ s, w i * ‖K i‖ ^ 2 ≤ 2 * (p - 1) * ∑ i ∈ s, w i * ‖H i‖ ^ 2) :
    ∑ i ∈ s, w i * hessForm p x y (H i) (K i) ≤ 0 := by
  rw [sum_hessForm_eq s w H K p hy hK]
  have hy' : 0 < ‖y‖ := norm_pos_iff.mpr hy
  -- the conformal identity again, now as `∑ w |K|² = 2 ∑ w k₁²`
  have hconf : ∑ i ∈ s, w i * ‖K i‖ ^ 2 = 2 * ∑ i ∈ s, w i * radPart y (K i) ^ 2 := by
    have h1 := sum_angPart_sq_eq s w K hy hK
    have h2 : ∑ i ∈ s, w i * ‖K i‖ ^ 2 =
        ∑ i ∈ s, w i * (radPart y (K i) ^ 2 + angPart y (K i) ^ 2) := by
      simp_rw [radPart_sq_add_angPart_sq hy]
    simp only [mul_add, Finset.sum_add_distrib] at h2
    linarith
  have hH : ∑ i ∈ s, w i * ‖H i‖ ^ 2 =
      ∑ i ∈ s, w i * radPart x (H i) ^ 2 + ∑ i ∈ s, w i * angPart x (H i) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    simp_rw [← mul_add, radPart_sq_add_angPart_sq hx]
  apply conformalForm_nonpos hp (norm_nonneg _) hy'
  · exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  · exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  · -- weighted Cauchy–Schwarz
    have := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => √(w i) * radPart x (H i))
      (fun i => √(w i) * radPart y (K i))
    have e : ∀ i ∈ s, √(w i) * radPart x (H i) * (√(w i) * radPart y (K i)) =
        w i * (radPart x (H i) * radPart y (K i)) := fun i hi => by
      have := Real.mul_self_sqrt (hw i hi)
      linear_combination (radPart x (H i) * radPart y (K i)) * this
    have e2 : ∀ (f : ℂ → ℂ → ℝ) (z : ℂ) (G : ι → ℂ), ∀ i ∈ s,
        (√(w i) * f z (G i)) ^ 2 = w i * f z (G i) ^ 2 := fun f z G i hi => by
      rw [mul_pow, Real.sq_sqrt (hw i hi)]
    rw [Finset.sum_congr rfl e, Finset.sum_congr rfl (e2 radPart x H),
      Finset.sum_congr rfl (e2 radPart y K)] at this
    exact this
  · rw [hconf, hH] at hsub
    linarith

/-! ### The discrete conformal step -/

/-- The four step directions `1, i, -1, -i`. -/
def stepDir : Fin 4 → ℂ := ![1, I, -1, -I]

/-- The `X`-increment of the step: modes `ε`, `ε²`, `ε̄` with amplitudes `α`, `β`, `δ`. -/
noncomputable def stepH (α β δ : ℂ) (j : Fin 4) : ℂ :=
  α * stepDir j + β * stepDir j ^ 2 + δ * conj (stepDir j)

/-- The `Y`-increment of the step: the transform `κ α ε̄` of the `ε`-mode. -/
noncomputable def stepK (κ α : ℂ) (j : Fin 4) : ℂ := κ * α * conj (stepDir j)

lemma sum_stepK_sq (κ α : ℂ) : ∑ j, ((1 : ℝ) : ℂ) * stepK κ α j ^ 2 = 0 := by
  simp [Fin.sum_univ_four, stepK, stepDir]
  ring_nf
  simp

lemma sum_norm_stepK_sq (κ α : ℂ) :
    ∑ j, (1 : ℝ) * ‖stepK κ α j‖ ^ 2 = 4 * (‖κ‖ ^ 2 * ‖α‖ ^ 2) := by
  simp [Fin.sum_univ_four, stepK, stepDir]
  ring

lemma sum_norm_stepH_sq (α β δ : ℂ) :
    ∑ j, (1 : ℝ) * ‖stepH α β δ j‖ ^ 2 = 4 * (‖α‖ ^ 2 + ‖β‖ ^ 2 + ‖δ‖ ^ 2) := by
  simp only [Fin.sum_univ_four, stepH, stepDir, one_mul, Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.mul_re, Complex.mul_im, sq]
  ring

/-- **The step of the conformal scheme decreases `U` to second order.** For `p ≥ 2`, `x ≠ 0 ≠ y`
and a transform constant with `p |κ|² ≤ 2(p - 1)`, the Hessian of `U(x, y) = Φ(|x|, |y|)` summed
over the four equally likely steps is nonpositive. -/
theorem sum_hessForm_step_nonpos {p : ℝ} {x y : ℂ} (hp : 2 ≤ p) (hx : x ≠ 0) (hy : y ≠ 0)
    (α β δ κ : ℂ) (hκ : p * ‖κ‖ ^ 2 ≤ 2 * (p - 1)) :
    ∑ j, hessForm p x y (stepH α β δ j) (stepK κ α j) ≤ 0 := by
  have h := sum_hessForm_nonpos Finset.univ (fun _ => (1 : ℝ)) (stepH α β δ) (stepK κ α) hp hx hy
    (fun _ _ => zero_le_one) (sum_stepK_sq κ α) (by
      rw [sum_norm_stepK_sq, sum_norm_stepH_sq]
      have : 0 ≤ ‖α‖ ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg ‖β‖, sq_nonneg ‖δ‖])
  simpa using h

/-! ### `hessForm` is the second derivative of `U` along a line -/

section Line

variable {p : ℝ} {A B : ℝ → ℝ} {A' B' t : ℝ}

lemma hasDerivAt_comp_bjΦ (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t)
    (ht : 0 < A t + B t) : HasDerivAt (fun t => bjΦ p (A t) (B t))
      (A' * (A t * bjΦa1 p (A t) (B t)) + B' * bjΦb p (A t) (B t)) t := by
  have h := (hB.sub (hA.const_mul (p - 1))).mul ((hA.add hB).rpow_const (p := p - 1)
    (Or.inl ht.ne'))
  convert h using 1
  · ext s; simp [bjΦ]
  unfold bjΦa1 bjΦb
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [show p - 1 - 1 = p - 2 by ring, rpow_sub_one_eq ht, rpow_sub_two_eq ht]
  ring

lemma hasDerivAt_comp_bjΦa (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t)
    (ht : 0 < A t + B t) : HasDerivAt (fun t => A t * bjΦa1 p (A t) (B t))
      (A' * bjΦaa p (A t) (B t) + B' * bjΦab p (A t) (B t)) t := by
  have h := hA.mul (((hA.add hB).rpow_const (p := p - 2) (Or.inl ht.ne')).const_mul
    (-(p * (p - 1))))
  convert h using 1
  · ext s; simp [bjΦa1]
  unfold bjΦaa bjΦab
  simp only [Pi.add_apply]
  rw [show p - 2 - 1 = p - 3 by ring, rpow_sub_two_eq ht]
  ring

lemma hasDerivAt_comp_bjΦb (hA : HasDerivAt A A' t) (hB : HasDerivAt B B' t)
    (ht : 0 < A t + B t) : HasDerivAt (fun t => bjΦb p (A t) (B t))
      (A' * bjΦab p (A t) (B t) + B' * bjΦbb p (A t) (B t)) t := by
  have h := ((hA.add hB).rpow_const (p := p - 2) (Or.inl ht.ne')).mul
    ((hA.add hB).add ((hB.sub (hA.const_mul (p - 1))).const_mul (p - 1)))
  convert h using 1
  · ext s; simp [bjΦb]
  unfold bjΦab bjΦbb
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [show p - 2 - 1 = p - 3 by ring, rpow_sub_two_eq ht]
  ring

end Line

lemma normSq_line (x H : ℂ) (t : ℝ) :
    normSq (x + t * H) = ‖x‖ ^ 2 + 2 * t * (H * conj x).re + t ^ 2 * ‖H‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply, Complex.mul_re]
  ring

/-- The radial coordinate moves along a line with speed `radPart`. -/
lemma hasDerivAt_norm_line {x H : ℂ} {t : ℝ} (hz : x + t * H ≠ 0) :
    HasDerivAt (fun t : ℝ => ‖x + t * H‖) (radPart (x + t * H) H) t := by
  have hq : HasDerivAt (fun t : ℝ => ‖x‖ ^ 2 + 2 * t * (H * conj x).re + t ^ 2 * ‖H‖ ^ 2)
      (2 * (H * conj x).re + 2 * t * ‖H‖ ^ 2) t := by
    have := (((hasDerivAt_id t).const_mul (2 * (H * conj x).re)).const_add (‖x‖ ^ 2)).add
      ((hasDerivAt_pow 2 t).const_mul (‖H‖ ^ 2))
    convert this using 1
    · ext t; simp; ring
    · simp; ring
  have hpos : 0 < ‖x‖ ^ 2 + 2 * t * (H * conj x).re + t ^ 2 * ‖H‖ ^ 2 := by
    rw [← normSq_line, Complex.normSq_pos]; exact hz
  have := hq.sqrt hpos.ne'
  have e : ∀ t : ℝ, ‖x + t * H‖ = √(‖x‖ ^ 2 + 2 * t * (H * conj x).re + t ^ 2 * ‖H‖ ^ 2) :=
    fun t => by rw [Complex.norm_def, normSq_line]
  simp_rw [e]
  convert this using 1
  unfold radPart
  rw [← e, Complex.norm_def, normSq_line, ← e]
  have hn : ‖x + t * H‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have : (H * conj (x + t * H)).re = (H * conj x).re + t * ‖H‖ ^ 2 := by
    rw [Complex.sq_norm]
    simp [Complex.mul_re, Complex.normSq_apply]
    ring
  rw [this]
  field_simp

/-- The radial speed changes at rate `h₂² / |x|` (the curvature term of the Hessian). -/
lemma hasDerivAt_radPart_line {x : ℂ} (hx : x ≠ 0) (H : ℂ) :
    HasDerivAt (fun t : ℝ => radPart (x + t * H) H) (angPart x H ^ 2 / ‖x‖) 0 := by
  have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have e : ∀ t : ℝ, radPart (x + t * H) H = ((H * conj x).re + t * ‖H‖ ^ 2) / ‖x + t * H‖ :=
    fun t => by
      unfold radPart
      congr 1
      rw [Complex.sq_norm]
      simp [Complex.mul_re, Complex.normSq_apply]
      ring
  simp_rw [e]
  have h0 : x + ((0 : ℝ) : ℂ) * H ≠ 0 := by simpa using hx
  have hn := hasDerivAt_norm_line h0
  have hl : HasDerivAt (fun t : ℝ => (H * conj x).re + t * ‖H‖ ^ 2) (‖H‖ ^ 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (‖H‖ ^ 2)).const_add ((H * conj x).re)
  have hd : ‖x + ((0 : ℝ) : ℂ) * H‖ ≠ 0 := by simpa using hx'.ne'
  convert hl.div hn hd using 1
  have hs := radPart_sq_add_angPart_sq hx H
  simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_mul] at hs ⊢
  unfold radPart at hs ⊢
  field_simp
  field_simp at hs
  linear_combination hs

/-- The first derivative of `t ↦ U(x + tH, y + tK)`. -/
noncomputable def lineU1 (p : ℝ) (x y H K : ℂ) (t : ℝ) : ℝ :=
  radPart (x + t * H) H * (‖x + t * H‖ * bjΦa1 p ‖x + t * H‖ ‖y + t * K‖)
    + radPart (y + t * K) K * bjΦb p ‖x + t * H‖ ‖y + t * K‖

theorem hasDerivAt_lineU {p : ℝ} {x y H K : ℂ} {t : ℝ} (hx : x + t * H ≠ 0)
    (hy : y + t * K ≠ 0) :
    HasDerivAt (fun t : ℝ => bjΦ p ‖x + t * H‖ ‖y + t * K‖) (lineU1 p x y H K t) t := by
  have ht : 0 < ‖x + t * H‖ + ‖y + t * K‖ := by
    have := norm_pos_iff.mpr hy; positivity
  exact hasDerivAt_comp_bjΦ (hasDerivAt_norm_line hx) (hasDerivAt_norm_line hy) ht

/-- **`hessForm` is the Hessian of `U`.** The second derivative of `t ↦ U(x + tH, y + tK)` at
`t = 0` is `hessForm p x y H K`, for `x ≠ 0 ≠ y`. -/
theorem hasDerivAt_lineU1 {p : ℝ} {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (H K : ℂ) :
    HasDerivAt (lineU1 p x y H K) (hessForm p x y H K) 0 := by
  have hx0 : x + ((0 : ℝ) : ℂ) * H ≠ 0 := by simpa using hx
  have hy0 : y + ((0 : ℝ) : ℂ) * K ≠ 0 := by simpa using hy
  have hA := hasDerivAt_norm_line hx0
  have hB := hasDerivAt_norm_line hy0
  have ht : 0 < ‖x + ((0 : ℝ) : ℂ) * H‖ + ‖y + ((0 : ℝ) : ℂ) * K‖ := by
    have := norm_pos_iff.mpr hy0; positivity
  have h := ((hasDerivAt_radPart_line hx H).mul (hasDerivAt_comp_bjΦa (p := p) hA hB ht)).add
    ((hasDerivAt_radPart_line hy K).mul (hasDerivAt_comp_bjΦb (p := p) hA hB ht))
  convert h using 1
  · ext t; rfl
  have hb : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  have ha : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  unfold hessForm
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  field_simp
  ring

/-- The second derivative along a line, as `deriv` of `deriv`. -/
theorem hasDerivAt_deriv_lineU {p : ℝ} {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (H K : ℂ) :
    HasDerivAt (deriv fun t : ℝ => bjΦ p ‖x + t * H‖ ‖y + t * K‖) (hessForm p x y H K) 0 := by
  refine (hasDerivAt_lineU1 hx hy H K).congr_of_eventuallyEq ?_
  have hc : Continuous fun t : ℝ => (x + t * H, y + t * K) := by fun_prop
  have hopen : IsOpen {z : ℂ × ℂ | z.1 ≠ 0 ∧ z.2 ≠ 0} :=
    (isOpen_ne.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  have hmem : (0 : ℝ) ∈ (fun t : ℝ => (x + t * H, y + t * K)) ⁻¹' {z | z.1 ≠ 0 ∧ z.2 ≠ 0} := by
    simpa using ⟨hx, hy⟩
  filter_upwards [(hopen.preimage hc).mem_nhds hmem] with t ht
  exact (hasDerivAt_lineU ht.1 ht.2).deriv

end MathlibExt.Probability.Martingale.BurkholderConformal
