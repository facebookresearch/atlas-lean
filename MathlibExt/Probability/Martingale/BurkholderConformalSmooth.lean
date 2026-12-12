/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Martingale.BurkholderConformalComplex

@[expose] public section

namespace MathlibExt.Probability.Martingale.BurkholderConformal

/-!
# A kink-free Bañuelos–Janakiraman function

`U(x, y) = Φ(|x|, |y|)` is not `C²` where `x = 0` or `y = 0`, which gets in the way of a
discrete-time (Taylor) version of the Bañuelos–Janakiraman inequality. Here the radii are
replaced by `√(|x|² + η²)` and `√(|y|² + η²)`:

`U_η(x, y) = Φ(√(|x|² + η²), √(|y|² + η²))`, `η ≠ 0`.

`U_η` is smooth on all of `ℂ × ℂ`, and the point of this file is that **its averaged Hessian
along a conformal increment is still nonpositive, everywhere, with the sharp constant**: no
exceptional set, no loss in `p/(p-1)`.

Along `(H, K)` the Hessian of `U_η` at `(x, y)` is (`a`, `b` the smoothed radii,
`u = Re(H x̄)/a`, `v = Re(K ȳ)/b`)

`Φ_aa u² + (Φ_a/a)(|H|² - u²) + 2 Φ_ab u v + Φ_bb v² + (Φ_b/b)(|K|² - v²)`,

which is `hessFormη`. Averaging with `∑ w K² = 0` gives `conformalForm` plus the correction
`σ (Φ_b/b - Φ_bb) s` with `σ = η²/b²`; that is `smoothForm`. The correction has no sign on its
own (`Φ_b/b - Φ_bb > 0` occurs for `p = 11/2`), but the cross term shrinks by the same factor:
`m² ≤ (1 - σ) X s`, and then the whole form is nonpositive (`smoothForm_nonpos`).

The route is our own; Bañuelos–Janakiraman work in continuous time and do not smooth `U`.

## Main results

* `bjΦb_div_sub_bjΦbb`: `Φ_b/b - Φ_bb = p(p-2) t^{p-3}(-b + (p-3)a - a²/b)`.
* `smoothForm_nonpos`: the smoothed second-order inequality.
* `sum_hessFormη_nonpos`, `sum_hessFormη_step_nonpos`: its lift to `ℂ × ℂ` and to the
  `{1, i, -1, -i}` step, at every point (no `x ≠ 0 ≠ y`).
* `hasDerivAt_smoothU_line`, `hasDerivAt_lineUη1`: `hessFormη` is the second derivative of
  `t ↦ U_η(x + tH, y + tK)`, at every `t`.
-/

open Complex ComplexConjugate

/-! ### The radial inequality with the smoothing correction -/

theorem bjΦb_div_sub_bjΦbb {p a b : ℝ} (hb : 0 < b) (ht : 0 < a + b) :
    bjΦb p a b / b - bjΦbb p a b =
      p * (p - 2) * (a + b) ^ (p - 3) * (-b + (p - 3) * a - a ^ 2 / b) := by
  unfold bjΦb bjΦbb
  rw [rpow_sub_two_eq ht]
  field_simp
  ring

/-- The averaged Hessian of the smoothed function: `conformalForm` plus `σ (Φ_b/b - Φ_bb) s`,
where `σ = η²/b²`. -/
noncomputable def smoothForm (p a b X Y m s σ : ℝ) : ℝ :=
  conformalForm p a b X Y m s + σ * (bjΦb p a b / b - bjΦbb p a b) * s

lemma add_two_mul_add_ge {X m s σ : ℝ} (hX : 0 ≤ X) (hs : 0 ≤ s) (hσ1 : σ ≤ 1)
    (hm : m ^ 2 ≤ (1 - σ) * X * s) : σ * s ≤ X + 2 * m + s := by
  have hu : 0 ≤ (1 - σ) * s := mul_nonneg (by linarith) hs
  by_contra h
  push Not at h
  nlinarith [sq_nonneg (X - (1 - σ) * s)]

/-- **Smoothed Bañuelos–Janakiraman inequality.** For `p ≥ 2`, `0 ≤ σ ≤ 1` and a cross moment
with `m² ≤ (1 - σ) X s`, the smoothed form is nonpositive under the sharp subordination
`p s ≤ (p - 1)(X + Y)`. At `σ = 0` this is `conformalForm_nonpos`. -/
theorem smoothForm_nonpos {p a b X Y m s σ : ℝ} (hp : 2 ≤ p) (ha : 0 ≤ a) (hb : 0 < b)
    (hX : 0 ≤ X) (hs : 0 ≤ s) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hm : m ^ 2 ≤ (1 - σ) * X * s)
    (hsub : p * s ≤ (p - 1) * (X + Y)) : smoothForm p a b X Y m s σ ≤ 0 := by
  have ht : 0 < a + b := by linarith
  unfold smoothForm
  rw [conformalForm_eq hb ht, bjΦb_div_sub_bjΦbb hb ht]
  set c := a ^ 2 / b with hc
  have hc0 : 0 ≤ c := by positivity
  have hats : a * (a + b) * s / b = s * (a + c) := by rw [hc]; field_simp; ring
  have hats' : p * (p - 2) * a * (a + b) * s / b = p * (p - 2) * (s * (a + c)) := by
    rw [← hats]; ring
  rw [hats']
  have hT := Real.rpow_nonneg ht.le (p - 3)
  have hgap := add_two_mul_add_ge hX hs hσ1 hm
  have hp2 : 0 ≤ p - 2 := by linarith
  have hpp : 0 ≤ p * (p - 1) * (p - 2) * a := by
    have : 0 ≤ p - 1 := by linarith
    have : 0 ≤ p := by linarith
    positivity
  have h1 : p * (a + b) * (p * s - (p - 1) * (X + Y)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  have h2 : p * (p - 1) * (p - 2) * a * (σ * s) ≤ p * (p - 1) * (p - 2) * a * (X + 2 * m + s) :=
    mul_le_mul_of_nonneg_left hgap hpp
  have h3 : 0 ≤ p * (p - 2) * s * (a + c + σ * (2 * a + b + c)) := by
    have : 0 ≤ p := by linarith
    positivity
  have hsum : p * (a + b) * (p * s - (p - 1) * (X + Y))
      - p * (p - 1) * (p - 2) * a * (X + 2 * m + s) - p * (p - 2) * (s * (a + c))
      + σ * (p * (p - 2) * (-b + (p - 3) * a - c)) * s ≤ 0 := by
    nlinarith
  have := mul_nonpos_of_nonneg_of_nonpos hT hsum
  linarith [this]

/-! ### The smoothed function on `ℂ × ℂ` -/

/-- The smoothed radius `√(|x|² + η²)`. -/
noncomputable def smoothNorm (η : ℝ) (x : ℂ) : ℝ := √(‖x‖ ^ 2 + η ^ 2)

/-- The smoothed Burkholder function `U_η(x, y) = Φ(√(|x|² + η²), √(|y|² + η²))`. -/
noncomputable def smoothU (p η : ℝ) (x y : ℂ) : ℝ := bjΦ p (smoothNorm η x) (smoothNorm η y)

/-- The radial speed `Re(H x̄)/√(|x|² + η²)` of the smoothed radius along `H`. -/
noncomputable def radη (η : ℝ) (x H : ℂ) : ℝ := (H * conj x).re / smoothNorm η x

/-- The Hessian of `U_η` at `(x, y)` along `(H, K)`. -/
noncomputable def hessFormη (p η : ℝ) (x y H K : ℂ) : ℝ :=
  let a := smoothNorm η x
  let b := smoothNorm η y
  bjΦaa p a b * radη η x H ^ 2 + bjΦa1 p a b * (‖H‖ ^ 2 - radη η x H ^ 2)
    + 2 * bjΦab p a b * (radη η x H * radη η y K) + bjΦbb p a b * radη η y K ^ 2
    + bjΦb p a b / b * (‖K‖ ^ 2 - radη η y K ^ 2)

lemma smoothNorm_pos {η : ℝ} (hη : η ≠ 0) (x : ℂ) : 0 < smoothNorm η x := by
  unfold smoothNorm
  have := pow_pos (abs_pos.mpr hη) 2
  rw [sq_abs] at this
  exact Real.sqrt_pos.mpr (by positivity)

lemma smoothNorm_sq {η : ℝ} (x : ℂ) : smoothNorm η x ^ 2 = ‖x‖ ^ 2 + η ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma re_mul_conj_sq_le (x H : ℂ) : (H * conj x).re ^ 2 ≤ ‖H‖ ^ 2 * ‖x‖ ^ 2 := by
  have h1 := Complex.abs_re_le_norm (H * conj x)
  have h2 : ‖H * conj x‖ = ‖H‖ * ‖x‖ := by rw [norm_mul, Complex.norm_conj]
  rw [h2] at h1
  have := sq_le_sq' (neg_le_of_abs_le h1) (le_of_abs_le h1)
  nlinarith [this]

lemma radη_sq_le (η : ℝ) (x H : ℂ) : radη η x H ^ 2 ≤ ‖H‖ ^ 2 := by
  unfold radη
  by_cases h0 : smoothNorm η x = 0
  · simp [h0]
  have hpos : 0 < smoothNorm η x ^ 2 := by positivity
  rw [div_pow, div_le_iff₀ hpos, smoothNorm_sq]
  nlinarith [re_mul_conj_sq_le x H, sq_nonneg η, sq_nonneg ‖H‖]

/-- `Re(z)² = (|z|² + Re(z²))/2`. -/
lemma re_sq_eq (z : ℂ) : z.re ^ 2 = (‖z‖ ^ 2 + (z ^ 2).re) / 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sq, Complex.mul_re]

/-- Conformality in the smoothed frame: with `∑ w K² = 0`, the radial moment of `K` is the
fraction `|y|²/b²` of half the total. -/
lemma sum_radη_sq_eq {ι : Type*} (s : Finset ι) (w : ι → ℝ) (K : ι → ℂ) {η : ℝ} (hη : η ≠ 0)
    (y : ℂ) (hK : ∑ i ∈ s, (w i : ℂ) * K i ^ 2 = 0) :
    ∑ i ∈ s, w i * radη η y (K i) ^ 2 =
      (1 - η ^ 2 / smoothNorm η y ^ 2) * ((∑ i ∈ s, w i * ‖K i‖ ^ 2) / 2) := by
  have hb := smoothNorm_pos hη y
  have hre : ∑ i ∈ s, w i * ((K i * conj y) ^ 2).re = 0 := by
    have : ∑ i ∈ s, w i * ((K i * conj y) ^ 2).re =
        ((∑ i ∈ s, (w i : ℂ) * K i ^ 2) * conj y ^ 2).re := by
      rw [Finset.sum_mul, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, mul_assoc, Complex.re_ofReal_mul]
    rw [this, hK, zero_mul, Complex.zero_re]
  have e : ∀ i ∈ s, w i * radη η y (K i) ^ 2 =
      (w i * ‖K i‖ ^ 2 * ‖y‖ ^ 2 + w i * ((K i * conj y) ^ 2).re) / (2 * smoothNorm η y ^ 2) :=
    fun i _ => by
      unfold radη
      rw [div_pow, re_sq_eq, norm_mul, Complex.norm_conj]
      field_simp
  rw [Finset.sum_congr rfl e, ← Finset.sum_div, Finset.sum_add_distrib, hre, ← Finset.sum_mul]
  have hb2 : smoothNorm η y ^ 2 ≠ 0 := by positivity
  have hsq := smoothNorm_sq (η := η) y
  field_simp
  rw [hsq]
  ring

/-- Averages of `hessFormη` along increments with `∑ w K² = 0` are `smoothForm`. -/
theorem sum_hessFormη_eq {ι : Type*} (s : Finset ι) (w : ι → ℝ) (H K : ι → ℂ) (p : ℝ)
    {η : ℝ} (hη : η ≠ 0) (x y : ℂ) (hK : ∑ i ∈ s, (w i : ℂ) * K i ^ 2 = 0) :
    ∑ i ∈ s, w i * hessFormη p η x y (H i) (K i) =
      smoothForm p (smoothNorm η x) (smoothNorm η y) (∑ i ∈ s, w i * radη η x (H i) ^ 2)
        (∑ i ∈ s, w i * (‖H i‖ ^ 2 - radη η x (H i) ^ 2))
        (∑ i ∈ s, w i * (radη η x (H i) * radη η y (K i)))
        ((∑ i ∈ s, w i * ‖K i‖ ^ 2) / 2) (η ^ 2 / smoothNorm η y ^ 2) := by
  set a := smoothNorm η x
  set b := smoothNorm η y
  have hb : 0 < b := smoothNorm_pos hη y
  have hv := sum_radη_sq_eq s w K hη y hK
  calc ∑ i ∈ s, w i * hessFormη p η x y (H i) (K i)
      = bjΦaa p a b * ∑ i ∈ s, w i * radη η x (H i) ^ 2
        + bjΦa1 p a b * ∑ i ∈ s, w i * (‖H i‖ ^ 2 - radη η x (H i) ^ 2)
        + 2 * bjΦab p a b * ∑ i ∈ s, w i * (radη η x (H i) * radη η y (K i))
        + (bjΦbb p a b - bjΦb p a b / b) * ∑ i ∈ s, w i * radη η y (K i) ^ 2
        + bjΦb p a b / b * ∑ i ∈ s, w i * ‖K i‖ ^ 2 := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by unfold hessFormη; ring
    _ = _ := by rw [hv]; unfold smoothForm conformalForm; ring

/-- **Smoothed Bañuelos–Janakiraman on `ℂ × ℂ`.** For `p ≥ 2`, `η ≠ 0`, nonnegative weights,
`∑ w K² = 0` and `p ∑ w |K|² ≤ 2(p - 1) ∑ w |H|²`, the averaged Hessian of `U_η` is
nonpositive at **every** point `(x, y)`. -/
theorem sum_hessFormη_nonpos {ι : Type*} (s : Finset ι) (w : ι → ℝ) (H K : ι → ℂ) {p η : ℝ}
    (hp : 2 ≤ p) (hη : η ≠ 0) (x y : ℂ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hK : ∑ i ∈ s, (w i : ℂ) * K i ^ 2 = 0)
    (hsub : p * ∑ i ∈ s, w i * ‖K i‖ ^ 2 ≤ 2 * (p - 1) * ∑ i ∈ s, w i * ‖H i‖ ^ 2) :
    ∑ i ∈ s, w i * hessFormη p η x y (H i) (K i) ≤ 0 := by
  rw [sum_hessFormη_eq s w H K p hη x y hK]
  have hb := smoothNorm_pos hη y
  have hv := sum_radη_sq_eq s w K hη y hK
  have hb2 : 0 < smoothNorm η y ^ 2 := by positivity
  have hσ1 : η ^ 2 / smoothNorm η y ^ 2 ≤ 1 := by
    rw [div_le_one hb2, smoothNorm_sq]; nlinarith [sq_nonneg ‖y‖]
  apply smoothForm_nonpos hp (smoothNorm_pos hη x).le hb
  · exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  · exact div_nonneg (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
      zero_le_two
  · positivity
  · exact hσ1
  · -- weighted Cauchy–Schwarz, then conformality
    have := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => √(w i) * radη η x (H i))
      (fun i => √(w i) * radη η y (K i))
    have e : ∀ i ∈ s, √(w i) * radη η x (H i) * (√(w i) * radη η y (K i)) =
        w i * (radη η x (H i) * radη η y (K i)) := fun i hi => by
      have := Real.mul_self_sqrt (hw i hi)
      linear_combination (radη η x (H i) * radη η y (K i)) * this
    have e2 : ∀ (z : ℂ) (G : ι → ℂ), ∀ i ∈ s,
        (√(w i) * radη η z (G i)) ^ 2 = w i * radη η z (G i) ^ 2 := fun z G i hi => by
      rw [mul_pow, Real.sq_sqrt (hw i hi)]
    rw [Finset.sum_congr rfl e, Finset.sum_congr rfl (e2 x H),
      Finset.sum_congr rfl (e2 y K), hv] at this
    linarith
  · have hH : ∑ i ∈ s, w i * radη η x (H i) ^ 2 + ∑ i ∈ s, w i * (‖H i‖ ^ 2 - radη η x (H i) ^ 2)
        = ∑ i ∈ s, w i * ‖H i‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hH]
    linarith

/-- **The step of the conformal scheme decreases `U_η` to second order, everywhere.** -/
theorem sum_hessFormη_step_nonpos {p η : ℝ} (hp : 2 ≤ p) (hη : η ≠ 0) (x y : ℂ)
    (α β δ κ : ℂ) (hκ : p * ‖κ‖ ^ 2 ≤ 2 * (p - 1)) :
    ∑ j, hessFormη p η x y (stepH α β δ j) (stepK κ α j) ≤ 0 := by
  have h := sum_hessFormη_nonpos Finset.univ (fun _ => (1 : ℝ)) (stepH α β δ) (stepK κ α) hp hη
    x y (fun _ _ => zero_le_one) (sum_stepK_sq κ α) (by
      rw [sum_norm_stepK_sq, sum_norm_stepH_sq]
      have : 0 ≤ ‖α‖ ^ 2 := sq_nonneg _
      nlinarith [sq_nonneg ‖β‖, sq_nonneg ‖δ‖])
  simpa using h

/-! ### `hessFormη` is the second derivative of `U_η` along a line -/

lemma re_mul_conj_line (x H : ℂ) (t : ℝ) :
    (H * conj (x + t * H)).re = (H * conj x).re + t * ‖H‖ ^ 2 := by
  rw [Complex.sq_norm]
  simp [Complex.mul_re, Complex.normSq_apply]
  ring

lemma smoothNorm_line (η : ℝ) (x H : ℂ) (t : ℝ) : smoothNorm η (x + t * H) =
    √(‖x‖ ^ 2 + η ^ 2 + 2 * t * (H * conj x).re + t ^ 2 * ‖H‖ ^ 2) := by
  unfold smoothNorm
  rw [← Complex.normSq_eq_norm_sq, normSq_line]
  ring_nf

/-- The smoothed radius moves along a line with speed `radη`. -/
lemma hasDerivAt_smoothNorm_line {η : ℝ} (hη : η ≠ 0) (x H : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => smoothNorm η (x + t * H)) (radη η (x + t * H) H) t := by
  have hq : HasDerivAt (fun t : ℝ => ‖x‖ ^ 2 + η ^ 2 + 2 * t * (H * conj x).re + t ^ 2 * ‖H‖ ^ 2)
      (2 * (H * conj x).re + 2 * t * ‖H‖ ^ 2) t := by
    have := (((hasDerivAt_id t).const_mul (2 * (H * conj x).re)).const_add
      (‖x‖ ^ 2 + η ^ 2)).add ((hasDerivAt_pow 2 t).const_mul (‖H‖ ^ 2))
    convert this using 1
    · ext t; simp; ring
    · simp; ring
  have hpos : 0 < ‖x‖ ^ 2 + η ^ 2 + 2 * t * (H * conj x).re + t ^ 2 * ‖H‖ ^ 2 := by
    have := smoothNorm_pos hη (x + t * H)
    rw [smoothNorm_line] at this
    exact Real.sqrt_pos.mp this
  have := hq.sqrt hpos.ne'
  simp_rw [smoothNorm_line η x H]
  convert this using 1
  unfold radη
  rw [smoothNorm_line, re_mul_conj_line]
  have hs : √(‖x‖ ^ 2 + η ^ 2 + 2 * t * (H * conj x).re + t ^ 2 * ‖H‖ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hpos).ne'
  field_simp

/-- The radial speed changes at rate `(|H|² - radη²)/a`. -/
lemma hasDerivAt_radη_line {η : ℝ} (hη : η ≠ 0) (x H : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => radη η (x + t * H) H)
      ((‖H‖ ^ 2 - radη η (x + t * H) H ^ 2) / smoothNorm η (x + t * H)) t := by
  have e : ∀ t : ℝ, radη η (x + t * H) H =
      ((H * conj x).re + t * ‖H‖ ^ 2) / smoothNorm η (x + t * H) :=
    fun t => by unfold radη; rw [re_mul_conj_line]
  simp_rw [e]
  have hl : HasDerivAt (fun t : ℝ => (H * conj x).re + t * ‖H‖ ^ 2) (‖H‖ ^ 2) t := by
    simpa using ((hasDerivAt_id t).mul_const (‖H‖ ^ 2)).const_add ((H * conj x).re)
  have hn := hasDerivAt_smoothNorm_line hη x H t
  have hd := (smoothNorm_pos hη (x + t * H)).ne'
  convert hl.div hn hd using 1
  rw [← e]
  unfold radη
  rw [re_mul_conj_line]
  generalize smoothNorm η (x + t * H) = A at hd ⊢
  field_simp

/-- The first derivative of `t ↦ U_η(x + tH, y + tK)`. -/
noncomputable def lineUη1 (p η : ℝ) (x y H K : ℂ) (t : ℝ) : ℝ :=
  radη η (x + t * H) H * (smoothNorm η (x + t * H) *
      bjΦa1 p (smoothNorm η (x + t * H)) (smoothNorm η (y + t * K)))
    + radη η (y + t * K) K * bjΦb p (smoothNorm η (x + t * H)) (smoothNorm η (y + t * K))

theorem hasDerivAt_smoothU_line {p η : ℝ} (hη : η ≠ 0) (x y H K : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => smoothU p η (x + t * H) (y + t * K)) (lineUη1 p η x y H K t) t := by
  have ht : 0 < smoothNorm η (x + t * H) + smoothNorm η (y + t * K) := by
    have := smoothNorm_pos hη (x + t * H); have := smoothNorm_pos hη (y + t * K); positivity
  exact hasDerivAt_comp_bjΦ (hasDerivAt_smoothNorm_line hη x H t)
    (hasDerivAt_smoothNorm_line hη y K t) ht

/-- **`hessFormη` is the Hessian of `U_η`**, at every point of every line. -/
theorem hasDerivAt_lineUη1 {p η : ℝ} (hη : η ≠ 0) (x y H K : ℂ) (t : ℝ) :
    HasDerivAt (lineUη1 p η x y H K) (hessFormη p η (x + t * H) (y + t * K) H K) t := by
  have hA := hasDerivAt_smoothNorm_line hη x H t
  have hB := hasDerivAt_smoothNorm_line hη y K t
  have ha := smoothNorm_pos hη (x + t * H)
  have hb := smoothNorm_pos hη (y + t * K)
  have ht : 0 < smoothNorm η (x + t * H) + smoothNorm η (y + t * K) := by positivity
  have h := ((hasDerivAt_radη_line hη x H t).mul (hasDerivAt_comp_bjΦa (p := p) hA hB ht)).add
    ((hasDerivAt_radη_line hη y K t).mul (hasDerivAt_comp_bjΦb (p := p) hA hB ht))
  convert h using 1
  · ext s; rfl
  unfold hessFormη
  simp only
  field_simp
  ring

/-- The second derivative along a line, as `deriv` of `deriv`, at every `t`. -/
theorem hasDerivAt_deriv_smoothU_line {p η : ℝ} (hη : η ≠ 0) (x y H K : ℂ) (t : ℝ) :
    HasDerivAt (deriv fun t : ℝ => smoothU p η (x + t * H) (y + t * K))
      (hessFormη p η (x + t * H) (y + t * K) H K) t := by
  have : (deriv fun t : ℝ => smoothU p η (x + t * H) (y + t * K)) = lineUη1 p η x y H K :=
    funext fun s => (hasDerivAt_smoothU_line hη x y H K s).deriv
  rw [this]
  exact hasDerivAt_lineUη1 hη x y H K t

end MathlibExt.Probability.Martingale.BurkholderConformal
