/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.Legendre

/-!
# Uniqueness for the Gauss equation and the differential pullback

Uniqueness of the solution of the self-adjoint Gauss equation `(x(1-x)y')' = (3/16) y` that is
normalized at the regular singular point `0`, and the resulting transformation formula
`F (A x) * N x = F x` for a solution pulled back along `A` with multiplier `1/N`.
-/

@[expose] public section

open Filter Topology Finset Real
noncomputable section
namespace Legendre14

/-! ## Differential pullback

* `F_ge_one`: `1 ≤ F x` on `[0,1)`.
* `gauss_unique`: a solution `y` of `(x(1-x)y')' = (3/16) y` on `(0,b)` with `y → 1` and
  `x(1-x)y' → 0` as `x → 0⁺` equals `F` (Wronskian argument at the regular singular point `0`).
* `pullback_transform`: if `A : (0,b) → (0,1)` and `N` satisfy
    `N² · x(1-x) A' = d · A(1-A)`  (the multiplier is `m = 1/N`) and
    `(x(1-x) N')' = (3/16) (N - d A'/N)`  (pulled-back Gauss equation; equivalent to the
    Schwarzian identity), with cusp limits `A → 0`, `N → 1`, `x(1-x)N' → 0` at `0⁺`, then
    `F (A x) * N x = F x` on all of `(0,b)`.
-/

lemma F_ge_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) : 1 ≤ F x := by
  have hs : Summable (fun n => a n * x ^ n) :=
    ps_summable a 1 abs_a_le (abs_lt.mpr ⟨by linarith, hx1⟩)
  have h := hs.le_tsum 0 (fun n _ => mul_nonneg (a_nonneg n) (pow_nonneg hx0 n))
  simpa [F, a_zero] using h

private lemma F_tendsto_zero : Tendsto F (𝓝[>] 0) (𝓝 1) := by
  have h := (F_hasDerivAt (x := 0) (by simp)).continuousAt.tendsto
  rw [F_zero] at h
  exact h.mono_left nhdsWithin_le_nhds

private lemma g_tendsto_zero : Tendsto g (𝓝[>] 0) (𝓝 0) := by
  have h := (g_hasDerivAt (x := 0) (by simp)).continuousAt.tendsto
  have h0 : g 0 = 0 := by simp [g]
  rw [h0] at h
  exact h.mono_left nhdsWithin_le_nhds

/-- A function that is constant on `(0,b)` and tends to `L` at `0⁺` equals `L` there. -/
private lemma eq_of_const_of_tendsto {b L : ℝ} (f : ℝ → ℝ)
    (hc : ∀ x ∈ Set.Ioo (0 : ℝ) b, ∀ y ∈ Set.Ioo (0 : ℝ) b, f x = f y)
    (hl : Tendsto f (𝓝[>] 0) (𝓝 L)) : ∀ x ∈ Set.Ioo (0 : ℝ) b, f x = L := by
  intro x hx
  have hb : (0 : ℝ) < b := hx.1.trans hx.2
  have hev : f =ᶠ[𝓝[>] 0] fun _ => f x := by
    filter_upwards [Ioo_mem_nhdsGT hb] with y hy
    exact hc y hy x hx
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hl

private theorem gauss_unique {b : ℝ} (hb : b ≤ 1) (y yd : ℝ → ℝ)
    (hy : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt y (yd x) x)
    (hode : ∀ x ∈ Set.Ioo (0 : ℝ) b,
      HasDerivAt (fun t => t * (1 - t) * yd t) (3 / 16 * y x) x)
    (hy0 : Tendsto y (𝓝[>] 0) (𝓝 1))
    (hyd0 : Tendsto (fun t => t * (1 - t) * yd t) (𝓝[>] 0) (𝓝 0)) :
    ∀ x ∈ Set.Ioo (0 : ℝ) b, y x = F x := by
  have habs : ∀ x ∈ Set.Ioo (0 : ℝ) b, |x| < 1 := fun x hx =>
    abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hFpos : ∀ x ∈ Set.Ioo (0 : ℝ) b, 0 < F x := fun x hx =>
    lt_of_lt_of_le one_pos (F_ge_one hx.1.le (by linarith [hx.2]))
  -- the Wronskian `F · (x(1-x) y') - g · y` is constant
  set Wr : ℝ → ℝ := fun t => F t * (t * (1 - t) * yd t) - g t * y t with hWr
  have hWd : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt Wr 0 x := by
    intro x hx
    have h1 := F_hasDerivAt (habs x hx)
    have h2 := g_hasDerivAt (habs x hx)
    have := (h1.fun_mul (hode x hx)).fun_sub (h2.fun_mul (hy x hx))
    convert this using 1
    simp only [g]; ring
  have hWc : ∀ x ∈ Set.Ioo (0 : ℝ) b, ∀ z ∈ Set.Ioo (0 : ℝ) b, Wr x = Wr z := by
    intro x hx z hz
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (hWd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hWd t ht).deriv) hx hz
  have hWl : Tendsto Wr (𝓝[>] 0) (𝓝 0) := by
    have := (F_tendsto_zero.mul hyd0).sub (g_tendsto_zero.mul hy0)
    simpa using this
  have hW0 := eq_of_const_of_tendsto Wr hWc hWl
  -- hence `y / F` is constant
  have hrd : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt (fun t => y t / F t) 0 x := by
    intro x hx
    have h := (hy x hx).fun_div (F_hasDerivAt (habs x hx)) (hFpos x hx).ne'
    convert h using 1
    have hw := hW0 x hx
    simp only [hWr, g] at hw
    have hxpos : 0 < x * (1 - x) := mul_pos hx.1 (by linarith [hx.2])
    have key : yd x * F x - y x * F1 x = 0 := by
      have : x * (1 - x) * (yd x * F x - y x * F1 x) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hxpos.ne'
      · exact h0
    rw [key, zero_div]
  have hrc : ∀ x ∈ Set.Ioo (0 : ℝ) b, ∀ z ∈ Set.Ioo (0 : ℝ) b,
      y x / F x = y z / F z := by
    intro x hx z hz
    exact isOpen_Ioo.is_const_of_deriv_eq_zero (f := fun t => y t / F t) isPreconnected_Ioo
      (fun t ht => (hrd t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hrd t ht).deriv) hx hz
  have hrl : Tendsto (fun t => y t / F t) (𝓝[>] 0) (𝓝 1) := by
    have h := hy0.div F_tendsto_zero one_ne_zero
    rw [div_one] at h
    exact h
  intro x hx
  have := eq_of_const_of_tendsto (fun t => y t / F t) hrc hrl x hx
  have hF := (hFpos x hx).ne'
  field_simp at this
  linarith

/-- **Differential pullback.** A degree-`d` transformation `F(A x) = F(x) / N(x)` holds on the whole
interval `(0,b)` as soon as `(A, N)` satisfy the multiplier relation and the pulled-back Gauss
equation there, and have the cusp behaviour of the analytic branch through `x = 0`. -/
theorem pullback_transform {b d : ℝ} (hb : b ≤ 1) (hd : 0 < d) (A Ad N Nd : ℝ → ℝ)
    (hA : ∀ x ∈ Set.Ioo (0 : ℝ) b, A x ∈ Set.Ioo (0 : ℝ) 1)
    (hAd : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt A (Ad x) x)
    (hNd : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt N (Nd x) x)
    (hrel : ∀ x ∈ Set.Ioo (0 : ℝ) b, N x ^ 2 * (x * (1 - x) * Ad x) = d * (A x * (1 - A x)))
    (hode : ∀ x ∈ Set.Ioo (0 : ℝ) b,
      HasDerivAt (fun t => t * (1 - t) * Nd t) (3 / 16 * (N x - d * Ad x / N x)) x)
    (hA0 : Tendsto A (𝓝[>] 0) (𝓝 0)) (hN0 : Tendsto N (𝓝[>] 0) (𝓝 1))
    (hNd0 : Tendsto (fun t => t * (1 - t) * Nd t) (𝓝[>] 0) (𝓝 0)) :
    ∀ x ∈ Set.Ioo (0 : ℝ) b, F (A x) * N x = F x := by
  intro x0 hx0
  have hb0 : (0 : ℝ) < b := hx0.1.trans hx0.2
  have hAabs : ∀ x ∈ Set.Ioo (0 : ℝ) b, |A x| < 1 := fun x hx =>
    abs_lt.mpr ⟨by linarith [(hA x hx).1], (hA x hx).2⟩
  have hNne : ∀ x ∈ Set.Ioo (0 : ℝ) b, N x ≠ 0 := by
    intro x hx h
    have h2 : d * (A x * (1 - A x)) = 0 := by rw [← hrel x hx, h]; ring
    have hpos : 0 < d * (A x * (1 - A x)) :=
      mul_pos hd (mul_pos (hA x hx).1 (by linarith [(hA x hx).2]))
    linarith
  set y : ℝ → ℝ := fun t => F (A t) * N t with hy
  set yd : ℝ → ℝ := fun t => F1 (A t) * Ad t * N t + F (A t) * Nd t with hyd
  set Y2 : ℝ → ℝ := fun t => d * g (A t) / N t + t * (1 - t) * Nd t * F (A t) with hY2
  have hYeq : ∀ x ∈ Set.Ioo (0 : ℝ) b, x * (1 - x) * yd x = Y2 x := by
    intro x hx
    have hN := hNne x hx
    simp only [hyd, hY2, g]
    field_simp
    linear_combination (F1 (A x)) * hrel x hx
  have hyD : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt y (yd x) x := by
    intro x hx
    exact ((F_hasDerivAt (hAabs x hx)).comp x (hAd x hx)).fun_mul (hNd x hx)
  have hY2D : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt Y2 (3 / 16 * y x) x := by
    intro x hx
    have hN := hNne x hx
    have h1 := (((g_hasDerivAt (hAabs x hx)).comp x (hAd x hx)).const_mul d).fun_div
      (hNd x hx) hN
    have h2 := (hode x hx).fun_mul ((F_hasDerivAt (hAabs x hx)).comp x (hAd x hx))
    have h3 := h1.fun_add h2
    refine (h3 : HasDerivAt Y2 _ x).congr_deriv ?_
    simp only [hy, g, Function.comp]
    field_simp
    linear_combination (16 * F1 (A x) * Nd x) * hrel x hx
  have hodey : ∀ x ∈ Set.Ioo (0 : ℝ) b,
      HasDerivAt (fun t => t * (1 - t) * yd t) (3 / 16 * y x) x := by
    intro x hx
    refine (hY2D x hx).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact hYeq t ht
  have hFA : Tendsto (fun t => F (A t)) (𝓝[>] 0) (𝓝 1) := by
    have h := (F_hasDerivAt (x := 0) (by simp)).continuousAt.tendsto.comp hA0
    rw [F_zero] at h
    exact h
  have hgA : Tendsto (fun t => g (A t)) (𝓝[>] 0) (𝓝 0) := by
    have h := (g_hasDerivAt (x := 0) (by simp)).continuousAt.tendsto.comp hA0
    have h0 : g 0 = 0 := by simp [g]
    rw [h0] at h
    exact h
  have hy0 : Tendsto y (𝓝[>] 0) (𝓝 1) := by
    simpa using hFA.mul hN0
  have hY20 : Tendsto Y2 (𝓝[>] 0) (𝓝 0) := by
    have := ((hgA.const_mul d).div hN0 one_ne_zero).add (hNd0.mul hFA)
    simpa using this
  have hyd0 : Tendsto (fun t => t * (1 - t) * yd t) (𝓝[>] 0) (𝓝 0) := by
    refine hY20.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hb0] with t ht
    exact (hYeq t ht).symm
  exact gauss_unique hb y yd hyD hodey hy0 hyd0 x0 hx0

/-- The specialisation used for Ramanujan's series: degree `d = 29`, multiplier `m = 1/N`. -/
theorem degree29_transform {b : ℝ} (hb : b ≤ 1) (A Ad N Nd : ℝ → ℝ)
    (hA : ∀ x ∈ Set.Ioo (0 : ℝ) b, A x ∈ Set.Ioo (0 : ℝ) 1)
    (hAd : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt A (Ad x) x)
    (hNd : ∀ x ∈ Set.Ioo (0 : ℝ) b, HasDerivAt N (Nd x) x)
    (hrel : ∀ x ∈ Set.Ioo (0 : ℝ) b, N x ^ 2 * (x * (1 - x) * Ad x) = 29 * (A x * (1 - A x)))
    (hode : ∀ x ∈ Set.Ioo (0 : ℝ) b,
      HasDerivAt (fun t => t * (1 - t) * Nd t) (3 / 16 * (N x - 29 * Ad x / N x)) x)
    (hA0 : Tendsto A (𝓝[>] 0) (𝓝 0)) (hN0 : Tendsto N (𝓝[>] 0) (𝓝 1))
    (hNd0 : Tendsto (fun t => t * (1 - t) * Nd t) (𝓝[>] 0) (𝓝 0)) :
    ∀ x ∈ Set.Ioo (0 : ℝ) b, F (A x) = F x / N x := by
  intro x hx
  have h := pullback_transform hb (by norm_num) A Ad N Nd hA hAd hNd hrel hode hA0 hN0 hNd0 x hx
  have hN : N x ≠ 0 := by
    intro h0
    have h2 : (29 : ℝ) * (A x * (1 - A x)) = 0 := by rw [← hrel x hx, h0]; ring
    have : 0 < 29 * (A x * (1 - A x)) :=
      mul_pos (by norm_num) (mul_pos (hA x hx).1 (by linarith [(hA x hx).2]))
    linarith
  rw [eq_div_iff hN]
  exact h

end Legendre14
