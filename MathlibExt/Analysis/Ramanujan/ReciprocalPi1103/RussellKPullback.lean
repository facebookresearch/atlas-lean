/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.PullbackExtension
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Differential pullback along a parametrised branch, and the Russell `K` certificate

Continues `PullbackExtension` after `degree29_transform`: `pullback_param`, `SchwarzE`,
`node_of_schwarz`, `RussellK`, `RussellK_jets`, `schwarzE_of_K`, `transform_of_schwarz`,
`transform_of_K`, `schwarzE_reparam`, `RussellK_reparam`.
-/

@[expose] public section

open Filter Topology Finset Real
noncomputable section
namespace Legendre14


/-! ## Parametric form

The branch is given by a parameter `t ∈ (t₀, t₁)` (for the Russell curve: `v`, or the flow of the
tangent field), the cusp being `t → t₀⁺`. No inverse function is needed. -/

private lemma eq_of_const_of_tendsto' {t₀ t₁ L : ℝ} (f : ℝ → ℝ)
    (hc : ∀ x ∈ Set.Ioo t₀ t₁, ∀ y ∈ Set.Ioo t₀ t₁, f x = f y)
    (hl : Tendsto f (𝓝[>] t₀) (𝓝 L)) : ∀ x ∈ Set.Ioo t₀ t₁, f x = L := by
  intro x hx
  have hb : t₀ < t₁ := hx.1.trans hx.2
  have hev : f =ᶠ[𝓝[>] t₀] fun _ => f x := by
    filter_upwards [Ioo_mem_nhdsGT hb] with y hy
    exact hc y hy x hx
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hl

/-- **Parametric differential pullback.** Along a parametrised branch `t ↦ (α t, β t)` with
`β' ≠ 0`, the multiplier relation `N² β(1-β) α' = d α(1-α) β'` and the pulled-back Gauss
equation for `M = β(1-β) N'/β'` (namely `M' = β' (3/16)(N - d α'/(β' N))`), together with the
cusp limits at `t₀⁺`, give `F(α t) · N t = F(β t)`. -/
private theorem pullback_param {t₀ t₁ d : ℝ} (hd : 0 < d) (α α1 β β1 N N1 : ℝ → ℝ)
    (hα : ∀ t ∈ Set.Ioo t₀ t₁, α t ∈ Set.Ioo (0 : ℝ) 1)
    (hβ : ∀ t ∈ Set.Ioo t₀ t₁, β t ∈ Set.Ioo (0 : ℝ) 1)
    (hαd : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt α (α1 t) t)
    (hβd : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt β (β1 t) t)
    (hβ1 : ∀ t ∈ Set.Ioo t₀ t₁, β1 t ≠ 0)
    (hNd : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt N (N1 t) t)
    (hrel : ∀ t ∈ Set.Ioo t₀ t₁,
      N t ^ 2 * (β t * (1 - β t) * α1 t) = d * (α t * (1 - α t)) * β1 t)
    (hode : ∀ t ∈ Set.Ioo t₀ t₁,
      HasDerivAt (fun s => β s * (1 - β s) * N1 s / β1 s)
        (3 / 16 * (β1 t * N t - d * α1 t / N t)) t)
    (hα0 : Tendsto α (𝓝[>] t₀) (𝓝 0)) (hβ0 : Tendsto β (𝓝[>] t₀) (𝓝 0))
    (hN0 : Tendsto N (𝓝[>] t₀) (𝓝 1))
    (hM0 : Tendsto (fun s => β s * (1 - β s) * N1 s / β1 s) (𝓝[>] t₀) (𝓝 0)) :
    ∀ t ∈ Set.Ioo t₀ t₁, F (α t) * N t = F (β t) := by
  have habs : ∀ x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 → |x| < 1 := fun x hx =>
    abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩
  have hNne : ∀ t ∈ Set.Ioo t₀ t₁, N t ≠ 0 := by
    intro t ht h
    have h2 : d * (α t * (1 - α t)) * β1 t = 0 := by rw [← hrel t ht, h]; ring
    have hpos : d * (α t * (1 - α t)) ≠ 0 :=
      (mul_pos hd (mul_pos (hα t ht).1 (by linarith [(hα t ht).2]))).ne'
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact hpos h3
    · exact hβ1 t ht h3
  have hFβpos : ∀ t ∈ Set.Ioo t₀ t₁, 0 < F (β t) := fun t ht =>
    lt_of_lt_of_le one_pos (F_ge_one (hβ t ht).1.le (hβ t ht).2)
  set M : ℝ → ℝ := fun s => β s * (1 - β s) * N1 s / β1 s with hM
  set y : ℝ → ℝ := fun s => F (α s) * N s with hy
  set yd : ℝ → ℝ := fun s => F1 (α s) * α1 s * N s + F (α s) * N1 s with hyd
  set Y2 : ℝ → ℝ := fun s => d * g (α s) / N s + M s * F (α s) with hY2
  have hYeq : ∀ t ∈ Set.Ioo t₀ t₁, β t * (1 - β t) * yd t / β1 t = Y2 t := by
    intro t ht
    have hN := hNne t ht
    have hb := hβ1 t ht
    simp only [hyd, hY2, hM, g]
    field_simp
    linear_combination (F1 (α t)) * hrel t ht
  have hyD : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt y (yd t) t := fun t ht =>
    ((F_hasDerivAt (habs _ (hα t ht))).comp t (hαd t ht)).fun_mul (hNd t ht)
  have hY2D : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt Y2 (β1 t * (3 / 16) * y t) t := by
    intro t ht
    have hN := hNne t ht
    have hb := hβ1 t ht
    have h1 := (((g_hasDerivAt (habs _ (hα t ht))).comp t (hαd t ht)).const_mul d).fun_div
      (hNd t ht) hN
    have h2 := (hode t ht).fun_mul ((F_hasDerivAt (habs _ (hα t ht))).comp t (hαd t ht))
    have h3 := h1.fun_add h2
    refine (h3 : HasDerivAt Y2 _ t).congr_deriv ?_
    simp only [hy, hM, g, Function.comp]
    field_simp
    linear_combination (16 * F1 (α t) * N1 t) * hrel t ht
  have hodey : ∀ t ∈ Set.Ioo t₀ t₁,
      HasDerivAt (fun s => β s * (1 - β s) * yd s / β1 s) (β1 t * (3 / 16) * y t) t := by
    intro t ht
    refine (hY2D t ht).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hYeq s hs
  -- Wronskian in the parameter
  set Wr : ℝ → ℝ := fun s => F (β s) * (β s * (1 - β s) * yd s / β1 s) - g (β s) * y s with hWr
  have hWd : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt Wr 0 t := by
    intro t ht
    have hb := hβ1 t ht
    have h1 := (F_hasDerivAt (habs _ (hβ t ht))).comp t (hβd t ht)
    have h2 := (g_hasDerivAt (habs _ (hβ t ht))).comp t (hβd t ht)
    have := (h1.fun_mul (hodey t ht)).fun_sub (h2.fun_mul (hyD t ht))
    refine (this : HasDerivAt Wr _ t).congr_deriv ?_
    simp only [g, Function.comp]
    field_simp
    ring
  have hWc : ∀ x ∈ Set.Ioo t₀ t₁, ∀ z ∈ Set.Ioo t₀ t₁, Wr x = Wr z := by
    intro x hx z hz
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hWd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hWd s hs).deriv) hx hz
  have hFα : Tendsto (fun s => F (α s)) (𝓝[>] t₀) (𝓝 1) := by
    have h := (F_hasDerivAt (x := 0) (by simp)).continuousAt.tendsto.comp hα0
    rw [F_zero] at h; exact h
  have hFβ : Tendsto (fun s => F (β s)) (𝓝[>] t₀) (𝓝 1) := by
    have h := (F_hasDerivAt (x := 0) (by simp)).continuousAt.tendsto.comp hβ0
    rw [F_zero] at h; exact h
  have hg0 : g 0 = 0 := by simp [g]
  have hgα : Tendsto (fun s => g (α s)) (𝓝[>] t₀) (𝓝 0) := by
    have h := (g_hasDerivAt (x := 0) (by simp)).continuousAt.tendsto.comp hα0
    rw [hg0] at h; exact h
  have hgβ : Tendsto (fun s => g (β s)) (𝓝[>] t₀) (𝓝 0) := by
    have h := (g_hasDerivAt (x := 0) (by simp)).continuousAt.tendsto.comp hβ0
    rw [hg0] at h; exact h
  have hy0 : Tendsto y (𝓝[>] t₀) (𝓝 1) := by simpa using hFα.mul hN0
  have hY20 : Tendsto Y2 (𝓝[>] t₀) (𝓝 0) := by
    have := ((hgα.const_mul d).div hN0 one_ne_zero).add (hM0.mul hFα)
    simpa using this
  intro t0 ht0
  have hb0 : t₀ < t₁ := ht0.1.trans ht0.2
  have hwyd0 : Tendsto (fun s => β s * (1 - β s) * yd s / β1 s) (𝓝[>] t₀) (𝓝 0) := by
    refine hY20.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hb0] with s hs
    exact (hYeq s hs).symm
  have hWl : Tendsto Wr (𝓝[>] t₀) (𝓝 0) := by
    have := (hFβ.mul hwyd0).sub (hgβ.mul hy0)
    simpa using this
  have hW0 := eq_of_const_of_tendsto' Wr hWc hWl
  have hrd : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt (fun s => y s / F (β s)) 0 t := by
    intro t ht
    have hb := hβ1 t ht
    have h := (hyD t ht).fun_div ((F_hasDerivAt (habs _ (hβ t ht))).comp t (hβd t ht))
      (hFβpos t ht).ne'
    refine h.congr_deriv ?_
    have hw := hW0 t ht
    simp only [hWr, g] at hw
    have hwpos : 0 < β t * (1 - β t) := mul_pos (hβ t ht).1 (by linarith [(hβ t ht).2])
    have key : yd t * F (β t) - y t * (F1 (β t) * β1 t) = 0 := by
      have e1 : β t * (1 - β t) / β1 t * (yd t * F (β t) - y t * (F1 (β t) * β1 t)) = 0 := by
        field_simp
        field_simp at hw
        linear_combination hw
      rcases mul_eq_zero.mp e1 with h0 | h0
      · exact absurd h0 (div_ne_zero hwpos.ne' hb)
      · exact h0
    simp only [Function.comp]
    rw [key, zero_div]
  have hrc : ∀ x ∈ Set.Ioo t₀ t₁, ∀ z ∈ Set.Ioo t₀ t₁, y x / F (β x) = y z / F (β z) := by
    intro x hx z hz
    exact isOpen_Ioo.is_const_of_deriv_eq_zero (f := fun s => y s / F (β s)) isPreconnected_Ioo
      (fun s hs => (hrd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hrd s hs).deriv) hx hz
  have hrl : Tendsto (fun s => y s / F (β s)) (𝓝[>] t₀) (𝓝 1) := by
    have h := hy0.div hFβ one_ne_zero
    rw [div_one] at h; exact h
  have := eq_of_const_of_tendsto' (fun s => y s / F (β s)) hrc hrl t0 ht0
  have hF := (hFβpos t0 ht0).ne'
  field_simp at this
  simpa [hy] using this


/-! ## From the Schwarzian identity to the pulled-back Gauss equation (generic calculus) -/

/-- The Schwarzian-difference polynomial in the 3-jets of `α, β`:
`E = 4 w_α² w_β² α'² β'² [(2 I(α) α'² + {α,t}) − (2 I(β) β'² + {β,t})]`, with
`I(x) = 1/(4w²) − 3/(16 w)`, `w = x(1-x)` (the invariant of the normal form of the Gauss
equation for `₂F₁(1/4,3/4;1;x)`). -/
def SchwarzE (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) : ℝ :=
  (4 - 3 * (a0 * (1 - a0))) * (b0 * (1 - b0)) ^ 2 * a1 ^ 4 * b1 ^ 2
    + 4 * (a0 * (1 - a0)) ^ 2 * (b0 * (1 - b0)) ^ 2 * (2 * a3 * a1 * b1 ^ 2 - 3 * a2 ^ 2 * b1 ^ 2)
    - (4 - 3 * (b0 * (1 - b0))) * (a0 * (1 - a0)) ^ 2 * b1 ^ 4 * a1 ^ 2
    - 4 * (a0 * (1 - a0)) ^ 2 * (b0 * (1 - b0)) ^ 2 * (2 * b3 * b1 * a1 ^ 2 - 3 * b2 ^ 2 * a1 ^ 2)

/-- `Q = N² = d α(1-α) β' / (β(1-β) α')`. -/
def Qf (d : ℝ) (α α1 β β1 : ℝ → ℝ) (t : ℝ) : ℝ :=
  d * (α t * (1 - α t)) * β1 t / (β t * (1 - β t) * α1 t)

/-- The `t`-derivative of `Qf`. -/
def Q1f (d : ℝ) (α α1 α2 β β1 β2 : ℝ → ℝ) (t : ℝ) : ℝ :=
  d * (((1 - 2 * α t) * α1 t * β1 t + α t * (1 - α t) * β2 t) * (β t * (1 - β t) * α1 t)
      - α t * (1 - α t) * β1 t * ((1 - 2 * β t) * β1 t * α1 t + β t * (1 - β t) * α2 t))
    / (β t * (1 - β t) * α1 t) ^ 2

theorem node_of_schwarz {t₀ t₁ d : ℝ} (hd : 0 < d) (α α1 α2 α3 β β1 β2 β3 : ℝ → ℝ)
    (hα : ∀ t ∈ Set.Ioo t₀ t₁, α t ∈ Set.Ioo (0 : ℝ) 1)
    (hβ : ∀ t ∈ Set.Ioo t₀ t₁, β t ∈ Set.Ioo (0 : ℝ) 1)
    (hα0d : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt α (α1 t) t)
    (hα1d : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt α1 (α2 t) t)
    (hα2d : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt α2 (α3 t) t)
    (hβ0d : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt β (β1 t) t)
    (hβ1d : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt β1 (β2 t) t)
    (hβ2d : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt β2 (β3 t) t)
    (hβ1 : ∀ t ∈ Set.Ioo t₀ t₁, β1 t ≠ 0)
    (hsgn : ∀ t ∈ Set.Ioo t₀ t₁, 0 < α1 t * β1 t)
    (hE : ∀ t ∈ Set.Ioo t₀ t₁,
      SchwarzE (α t) (α1 t) (α2 t) (α3 t) (β t) (β1 t) (β2 t) (β3 t) = 0) :
    ∀ t ∈ Set.Ioo t₀ t₁,
      HasDerivAt (fun s => √(Qf d α α1 β β1 s)) (Q1f d α α1 α2 β β1 β2 t / (2 * √(Qf d α α1 β β1 t))) t ∧
      √(Qf d α α1 β β1 t) ^ 2 * (β t * (1 - β t) * α1 t) = d * (α t * (1 - α t)) * β1 t ∧
      HasDerivAt (fun s => β s * (1 - β s) *
          (Q1f d α α1 α2 β β1 β2 s / (2 * √(Qf d α α1 β β1 s))) / β1 s)
        (3 / 16 * (β1 t * √(Qf d α α1 β β1 t) - d * α1 t / √(Qf d α α1 β β1 t))) t := by
  intro t ht
  have hα1 : α1 t ≠ 0 := by
    intro h; have := hsgn t ht; rw [h, zero_mul] at this; exact lt_irrefl _ this
  have hwa : 0 < α t * (1 - α t) := mul_pos (hα t ht).1 (by linarith [(hα t ht).2])
  have hwb : 0 < β t * (1 - β t) := mul_pos (hβ t ht).1 (by linarith [(hβ t ht).2])
  have hQpos : 0 < Qf d α α1 β β1 t := by
    unfold Qf
    have : d * (α t * (1 - α t)) * β1 t / (β t * (1 - β t) * α1 t)
        = d * (α t * (1 - α t)) * (α1 t * β1 t) / (β t * (1 - β t) * α1 t ^ 2) := by
      field_simp
    rw [this]
    have := hsgn t ht
    positivity
  -- derivative of Q
  have hden : β t * (1 - β t) * α1 t ≠ 0 := mul_ne_zero hwb.ne' hα1
  have hQd : HasDerivAt (Qf d α α1 β β1) (Q1f d α α1 α2 β β1 β2 t) t := by
    have hn := ((((hα0d t ht).fun_mul ((hasDerivAt_const t (1 : ℝ)).fun_sub (hα0d t ht))).const_mul d)).fun_mul
      (hβ1d t ht)
    have hm := ((hβ0d t ht).fun_mul ((hasDerivAt_const t (1 : ℝ)).fun_sub (hβ0d t ht))).fun_mul
      (hα1d t ht)
    have hq := hn.fun_div hm hden
    refine (hq : HasDerivAt (Qf d α α1 β β1) _ t).congr_deriv ?_
    unfold Q1f
    field_simp
    ring
  have hNd := hQd.sqrt hQpos.ne'
  have hsq : √(Qf d α α1 β β1 t) ^ 2 = Qf d α α1 β β1 t := Real.sq_sqrt hQpos.le
  have hb0 : β t ≠ 0 := (hβ t ht).1.ne'
  have hb1 : 1 - β t ≠ 0 := by linarith [(hβ t ht).2]
  have ha0 : α t ≠ 0 := (hα t ht).1.ne'
  have ha1 : 1 - α t ≠ 0 := by linarith [(hα t ht).2]
  have hn0 : √(Qf d α α1 β β1 t) ≠ 0 := (Real.sqrt_pos.mpr hQpos).ne'
  refine ⟨hNd, ?_, ?_⟩
  · rw [hsq]; unfold Qf; field_simp
  · have A0 := hα0d t ht; have A1 := hα1d t ht; have A2 := hα2d t ht
    have B0 := hβ0d t ht; have B1 := hβ1d t ht; have B2 := hβ2d t ht
    have oA := (hasDerivAt_const t (1 : ℝ)).fun_sub A0
    have oB := (hasDerivAt_const t (1 : ℝ)).fun_sub B0
    have tA := (hasDerivAt_const t (1 : ℝ)).fun_sub (A0.const_mul 2)
    have tB := (hasDerivAt_const t (1 : ℝ)).fun_sub (B0.const_mul 2)
    have T1 := ((tA.fun_mul A1).fun_mul B1).fun_add ((A0.fun_mul oA).fun_mul B2)
    have T2 := (B0.fun_mul oB).fun_mul A1
    have T3 := ((A0.fun_mul oA).fun_mul B1).fun_mul (((tB.fun_mul B1).fun_mul A1).fun_add
      ((B0.fun_mul oB).fun_mul A2))
    have hQ1d := (((T1.fun_mul T2).fun_sub T3).const_mul d).fun_div (T2.fun_pow 2)
      (pow_ne_zero 2 hden)
    have hq2 : deriv (Q1f d α α1 α2 β β1 β2) t = _ := hQ1d.deriv
    have hQ1d' : HasDerivAt (Q1f d α α1 α2 β β1 β2) (deriv (Q1f d α α1 α2 β β1 β2) t) t :=
      hQ1d.differentiableAt.hasDerivAt
    have hR := ((B0.fun_mul oB).fun_mul hQ1d').fun_div B1 (hβ1 t ht)
    have key : 2 * Qf d α α1 β β1 t *
          (((β1 t * (1 - β t) + β t * (0 - β1 t)) * Q1f d α α1 α2 β β1 β2 t +
            β t * (1 - β t) * deriv (Q1f d α α1 α2 β β1 β2) t) * β1 t - β t * (1 - β t) * Q1f d α α1 α2 β β1 β2 t * β2 t) / β1 t ^ 2
        - β t * (1 - β t) * Q1f d α α1 α2 β β1 β2 t / β1 t * Q1f d α α1 α2 β β1 β2 t
        - 3 / 4 * (β1 t * Qf d α α1 β β1 t ^ 2 - d * α1 t * Qf d α α1 β β1 t) = 0 := by
      rw [hq2]
      unfold Qf Q1f
      have hE' := hE t ht
      unfold SchwarzE at hE'
      field_simp
      push_cast
      linear_combination (α1 t * β t * d ^ 2 * (β t - 1) / β1 t) * hE'
    have hM := ((B0.fun_mul oB).fun_mul (hQ1d'.fun_div (hNd.const_mul 2) (mul_ne_zero two_ne_zero hn0))).fun_div B1 (hβ1 t ht)
    refine hM.congr_deriv ?_
    field_simp
    have hb1' := hβ1 t ht
    linear_combination (norm := skip) 16 * key + (-4*(3*(Qf d α α1 β β1 t)*β1 t^3 - 8*(Q1f d α α1 α2 β β1 β2 t)*β t^2*β2 t + 16*(Q1f d α α1 α2 β β1 β2 t)*β t*β1 t^2 + 8*(Q1f d α α1 α2 β β1 β2 t)*β t*β2 t - 8*(Q1f d α α1 α2 β β1 β2 t)*β1 t^2 - 3*α1 t*β1 t^2*d + 8*β t^2*β1 t*(deriv (Q1f d α α1 α2 β β1 β2) t) - 8*β t*β1 t*(deriv (Q1f d α α1 α2 β β1 β2) t) + 3*β1 t^3*(√(Qf d α α1 β β1 t))^2)/β1 t^2) * hsq
    field_simp
    ring

set_option linter.unusedVariables false

/-- Part 0 of `RussellK`. -/
def RussellK0 (S U S1 S2 S3 U1 U2 U3 : ℝ) : ℝ :=
  (8 : ℝ) * S ^ 5 * U ^ 2 * S1 ^ 2 * U1 * U3
  + (-12 : ℝ) * S ^ 5 * U ^ 2 * S1 ^ 2 * U2 ^ 2
  + (-8 : ℝ) * S ^ 5 * U ^ 2 * S1 * S3 * U1 ^ 2
  + (12 : ℝ) * S ^ 5 * U ^ 2 * S2 ^ 2 * U1 ^ 2
  + (4 : ℝ) * S ^ 5 * S1 ^ 2 * U1 ^ 4
  + (-8 : ℝ) * S ^ 4 * U ^ 3 * S1 ^ 3 * U3
  + (24 : ℝ) * S ^ 4 * U ^ 3 * S1 ^ 2 * S2 * U2
  + (8 : ℝ) * S ^ 4 * U ^ 3 * S1 ^ 2 * S3 * U1
  + (-16 : ℝ) * S ^ 4 * U ^ 3 * S1 ^ 2 * U1 * U3
  + (24 : ℝ) * S ^ 4 * U ^ 3 * S1 ^ 2 * U2 ^ 2
  + (-24 : ℝ) * S ^ 4 * U ^ 3 * S1 * S2 ^ 2 * U1
  + (16 : ℝ) * S ^ 4 * U ^ 3 * S1 * S3 * U1 ^ 2
  + (-24 : ℝ) * S ^ 4 * U ^ 3 * S2 ^ 2 * U1 ^ 2
  + (24 : ℝ) * S ^ 4 * U ^ 2 * S1 ^ 3 * U1 * U2
  + (-24 : ℝ) * S ^ 4 * U ^ 2 * S1 ^ 2 * S2 * U1 ^ 2
  + (-16 : ℝ) * S ^ 4 * U ^ 2 * S1 ^ 2 * U1 * U3
  + (24 : ℝ) * S ^ 4 * U ^ 2 * S1 ^ 2 * U2 ^ 2
  + (16 : ℝ) * S ^ 4 * U ^ 2 * S1 * S3 * U1 ^ 2
  + (-8 : ℝ) * S ^ 4 * U ^ 2 * S1 * U1 ^ 2 * U3
  + (24 : ℝ) * S ^ 4 * U ^ 2 * S1 * U1 * U2 ^ 2

/-- Part 1 of `RussellK`. -/
def RussellK1 (S U S1 S2 S3 U1 U2 U3 : ℝ) : ℝ :=
  (-24 : ℝ) * S ^ 4 * U ^ 2 * S2 ^ 2 * U1 ^ 2
  + (-24 : ℝ) * S ^ 4 * U ^ 2 * S2 * U1 ^ 2 * U2
  + (8 : ℝ) * S ^ 4 * U ^ 2 * S3 * U1 ^ 3
  + (-16 : ℝ) * S ^ 4 * U * S1 ^ 3 * U1 ^ 3
  + (-3 : ℝ) * S ^ 4 * U * S1 ^ 2 * U1 ^ 4
  + (-8 : ℝ) * S ^ 4 * S1 ^ 2 * U1 ^ 4
  + (-8 : ℝ) * S ^ 4 * S1 * U1 ^ 5
  + (16 : ℝ) * S ^ 3 * U ^ 4 * S1 ^ 3 * U3
  + (-48 : ℝ) * S ^ 3 * U ^ 4 * S1 ^ 2 * S2 * U2
  + (-16 : ℝ) * S ^ 3 * U ^ 4 * S1 ^ 2 * S3 * U1
  + (8 : ℝ) * S ^ 3 * U ^ 4 * S1 ^ 2 * U1 * U3
  + (-12 : ℝ) * S ^ 3 * U ^ 4 * S1 ^ 2 * U2 ^ 2
  + (48 : ℝ) * S ^ 3 * U ^ 4 * S1 * S2 ^ 2 * U1
  + (-8 : ℝ) * S ^ 3 * U ^ 4 * S1 * S3 * U1 ^ 2
  + (12 : ℝ) * S ^ 3 * U ^ 4 * S2 ^ 2 * U1 ^ 2
  + (-24 : ℝ) * S ^ 3 * U ^ 3 * S1 ^ 4 * U2
  + (24 : ℝ) * S ^ 3 * U ^ 3 * S1 ^ 3 * S2 * U1
  + (-48 : ℝ) * S ^ 3 * U ^ 3 * S1 ^ 3 * U1 * U2
  + (16 : ℝ) * S ^ 3 * U ^ 3 * S1 ^ 3 * U3
  + (48 : ℝ) * S ^ 3 * U ^ 3 * S1 ^ 2 * S2 * U1 ^ 2

/-- Part 2 of `RussellK`. -/
def RussellK2 (S U S1 S2 S3 U1 U2 U3 : ℝ) : ℝ :=
  (-48 : ℝ) * S ^ 3 * U ^ 3 * S1 ^ 2 * S2 * U2
  + (-16 : ℝ) * S ^ 3 * U ^ 3 * S1 ^ 2 * S3 * U1
  + (-16 : ℝ) * S ^ 3 * U ^ 3 * S1 ^ 2 * U1 * U3
  + (24 : ℝ) * S ^ 3 * U ^ 3 * S1 ^ 2 * U2 ^ 2
  + (48 : ℝ) * S ^ 3 * U ^ 3 * S1 * S2 ^ 2 * U1
  + (16 : ℝ) * S ^ 3 * U ^ 3 * S1 * S3 * U1 ^ 2
  + (16 : ℝ) * S ^ 3 * U ^ 3 * S1 * U1 ^ 2 * U3
  + (-48 : ℝ) * S ^ 3 * U ^ 3 * S1 * U1 * U2 ^ 2
  + (-24 : ℝ) * S ^ 3 * U ^ 3 * S2 ^ 2 * U1 ^ 2
  + (48 : ℝ) * S ^ 3 * U ^ 3 * S2 * U1 ^ 2 * U2
  + (-16 : ℝ) * S ^ 3 * U ^ 3 * S3 * U1 ^ 3
  + (21 : ℝ) * S ^ 3 * U ^ 2 * S1 ^ 4 * U1 ^ 2
  + (12 : ℝ) * S ^ 3 * U ^ 2 * S1 ^ 3 * U1 ^ 3
  + (-48 : ℝ) * S ^ 3 * U ^ 2 * S1 ^ 3 * U1 * U2
  + (48 : ℝ) * S ^ 3 * U ^ 2 * S1 ^ 2 * S2 * U1 ^ 2
  + (3 : ℝ) * S ^ 3 * U ^ 2 * S1 ^ 2 * U1 ^ 4
  + (-72 : ℝ) * S ^ 3 * U ^ 2 * S1 ^ 2 * U1 ^ 2 * U2
  + (8 : ℝ) * S ^ 3 * U ^ 2 * S1 ^ 2 * U1 * U3
  + (-12 : ℝ) * S ^ 3 * U ^ 2 * S1 ^ 2 * U2 ^ 2
  + (72 : ℝ) * S ^ 3 * U ^ 2 * S1 * S2 * U1 ^ 3

/-- Part 3 of `RussellK`. -/
def RussellK3 (S U S1 S2 S3 U1 U2 U3 : ℝ) : ℝ :=
  (-8 : ℝ) * S ^ 3 * U ^ 2 * S1 * S3 * U1 ^ 2
  + (16 : ℝ) * S ^ 3 * U ^ 2 * S1 * U1 ^ 2 * U3
  + (-48 : ℝ) * S ^ 3 * U ^ 2 * S1 * U1 * U2 ^ 2
  + (12 : ℝ) * S ^ 3 * U ^ 2 * S2 ^ 2 * U1 ^ 2
  + (48 : ℝ) * S ^ 3 * U ^ 2 * S2 * U1 ^ 2 * U2
  + (-16 : ℝ) * S ^ 3 * U ^ 2 * S3 * U1 ^ 3
  + (32 : ℝ) * S ^ 3 * U * S1 ^ 3 * U1 ^ 3
  + (22 : ℝ) * S ^ 3 * U * S1 ^ 2 * U1 ^ 4
  + (6 : ℝ) * S ^ 3 * U * S1 * U1 ^ 5
  + (4 : ℝ) * S ^ 3 * S1 ^ 2 * U1 ^ 4
  + (16 : ℝ) * S ^ 3 * S1 * U1 ^ 5
  + (4 : ℝ) * S ^ 3 * U1 ^ 6
  + (-8 : ℝ) * S ^ 2 * U ^ 5 * S1 ^ 3 * U3
  + (24 : ℝ) * S ^ 2 * U ^ 5 * S1 ^ 2 * S2 * U2
  + (8 : ℝ) * S ^ 2 * U ^ 5 * S1 ^ 2 * S3 * U1
  + (-24 : ℝ) * S ^ 2 * U ^ 5 * S1 * S2 ^ 2 * U1
  + (48 : ℝ) * S ^ 2 * U ^ 4 * S1 ^ 4 * U2
  + (-48 : ℝ) * S ^ 2 * U ^ 4 * S1 ^ 3 * S2 * U1
  + (24 : ℝ) * S ^ 2 * U ^ 4 * S1 ^ 3 * U1 * U2
  + (16 : ℝ) * S ^ 2 * U ^ 4 * S1 ^ 3 * U3

/-- Part 4 of `RussellK`. -/
def RussellK4 (S U S1 S2 S3 U1 U2 U3 : ℝ) : ℝ :=
  (-24 : ℝ) * S ^ 2 * U ^ 4 * S1 ^ 2 * S2 * U1 ^ 2
  + (-48 : ℝ) * S ^ 2 * U ^ 4 * S1 ^ 2 * S2 * U2
  + (-16 : ℝ) * S ^ 2 * U ^ 4 * S1 ^ 2 * S3 * U1
  + (64 : ℝ) * S ^ 2 * U ^ 4 * S1 ^ 2 * U1 * U3
  + (-96 : ℝ) * S ^ 2 * U ^ 4 * S1 ^ 2 * U2 ^ 2
  + (48 : ℝ) * S ^ 2 * U ^ 4 * S1 * S2 ^ 2 * U1
  + (-64 : ℝ) * S ^ 2 * U ^ 4 * S1 * S3 * U1 ^ 2
  + (-8 : ℝ) * S ^ 2 * U ^ 4 * S1 * U1 ^ 2 * U3
  + (24 : ℝ) * S ^ 2 * U ^ 4 * S1 * U1 * U2 ^ 2
  + (96 : ℝ) * S ^ 2 * U ^ 4 * S2 ^ 2 * U1 ^ 2
  + (-24 : ℝ) * S ^ 2 * U ^ 4 * S2 * U1 ^ 2 * U2
  + (8 : ℝ) * S ^ 2 * U ^ 4 * S3 * U1 ^ 3
  + (-10 : ℝ) * S ^ 2 * U ^ 3 * S1 ^ 5 * U1
  + (-12 : ℝ) * S ^ 2 * U ^ 3 * S1 ^ 4 * U1 ^ 2
  + (48 : ℝ) * S ^ 2 * U ^ 3 * S1 ^ 4 * U2
  + (-48 : ℝ) * S ^ 2 * U ^ 3 * S1 ^ 3 * S2 * U1
  + (-12 : ℝ) * S ^ 2 * U ^ 3 * S1 ^ 3 * U1 ^ 3
  + (96 : ℝ) * S ^ 2 * U ^ 3 * S1 ^ 3 * U1 * U2
  + (-8 : ℝ) * S ^ 2 * U ^ 3 * S1 ^ 3 * U3
  + (-96 : ℝ) * S ^ 2 * U ^ 3 * S1 ^ 2 * S2 * U1 ^ 2

/-- Part 5 of `RussellK`. -/
def RussellK5 (S U S1 S2 S3 U1 U2 U3 : ℝ) : ℝ :=
  (24 : ℝ) * S ^ 2 * U ^ 3 * S1 ^ 2 * S2 * U2
  + (8 : ℝ) * S ^ 2 * U ^ 3 * S1 ^ 2 * S3 * U1
  + (144 : ℝ) * S ^ 2 * U ^ 3 * S1 ^ 2 * U1 ^ 2 * U2
  + (64 : ℝ) * S ^ 2 * U ^ 3 * S1 ^ 2 * U1 * U3
  + (-96 : ℝ) * S ^ 2 * U ^ 3 * S1 ^ 2 * U2 ^ 2
  + (-24 : ℝ) * S ^ 2 * U ^ 3 * S1 * S2 ^ 2 * U1
  + (-144 : ℝ) * S ^ 2 * U ^ 3 * S1 * S2 * U1 ^ 3
  + (-64 : ℝ) * S ^ 2 * U ^ 3 * S1 * S3 * U1 ^ 2
  + (16 : ℝ) * S ^ 2 * U ^ 3 * S1 * U1 ^ 2 * U3
  + (-48 : ℝ) * S ^ 2 * U ^ 3 * S1 * U1 * U2 ^ 2
  + (96 : ℝ) * S ^ 2 * U ^ 3 * S2 ^ 2 * U1 ^ 2
  + (48 : ℝ) * S ^ 2 * U ^ 3 * S2 * U1 ^ 2 * U2
  + (-16 : ℝ) * S ^ 2 * U ^ 3 * S3 * U1 ^ 3
  + (-45 : ℝ) * S ^ 2 * U ^ 2 * S1 ^ 4 * U1 ^ 2
  + (-12 : ℝ) * S ^ 2 * U ^ 2 * S1 ^ 3 * U1 ^ 3
  + (24 : ℝ) * S ^ 2 * U ^ 2 * S1 ^ 3 * U1 * U2
  + (-24 : ℝ) * S ^ 2 * U ^ 2 * S1 ^ 2 * S2 * U1 ^ 2
  + (-21 : ℝ) * S ^ 2 * U ^ 2 * S1 ^ 2 * U1 ^ 4
  + (144 : ℝ) * S ^ 2 * U ^ 2 * S1 ^ 2 * U1 ^ 2 * U2
  + (-144 : ℝ) * S ^ 2 * U ^ 2 * S1 * S2 * U1 ^ 3

/-- Part 6 of `RussellK`. -/
def RussellK6 (S U S1 S2 S3 U1 U2 U3 : ℝ) : ℝ :=
  (-6 : ℝ) * S ^ 2 * U ^ 2 * S1 * U1 ^ 5
  + (48 : ℝ) * S ^ 2 * U ^ 2 * S1 * U1 ^ 3 * U2
  + (-8 : ℝ) * S ^ 2 * U ^ 2 * S1 * U1 ^ 2 * U3
  + (24 : ℝ) * S ^ 2 * U ^ 2 * S1 * U1 * U2 ^ 2
  + (-48 : ℝ) * S ^ 2 * U ^ 2 * S2 * U1 ^ 4
  + (-24 : ℝ) * S ^ 2 * U ^ 2 * S2 * U1 ^ 2 * U2
  + (8 : ℝ) * S ^ 2 * U ^ 2 * S3 * U1 ^ 3
  + (-16 : ℝ) * S ^ 2 * U * S1 ^ 3 * U1 ^ 3
  + (-43 : ℝ) * S ^ 2 * U * S1 ^ 2 * U1 ^ 4
  + (-4 : ℝ) * S ^ 2 * U * S1 * U1 ^ 5
  + (-3 : ℝ) * S ^ 2 * U * U1 ^ 6
  + (-8 : ℝ) * S ^ 2 * S1 * U1 ^ 5
  + (-8 : ℝ) * S ^ 2 * U1 ^ 6
  + (-24 : ℝ) * S * U ^ 5 * S1 ^ 4 * U2
  + (24 : ℝ) * S * U ^ 5 * S1 ^ 3 * S2 * U1
  + (-64 : ℝ) * S * U ^ 5 * S1 ^ 3 * U3
  + (192 : ℝ) * S * U ^ 5 * S1 ^ 2 * S2 * U2
  + (64 : ℝ) * S * U ^ 5 * S1 ^ 2 * S3 * U1
  + (-32 : ℝ) * S * U ^ 5 * S1 ^ 2 * U1 * U3
  + (48 : ℝ) * S * U ^ 5 * S1 ^ 2 * U2 ^ 2

/-- Part 7 of `RussellK`. -/
def RussellK7 (S U S1 S2 S3 U1 U2 U3 : ℝ) : ℝ :=
  (-192 : ℝ) * S * U ^ 5 * S1 * S2 ^ 2 * U1
  + (32 : ℝ) * S * U ^ 5 * S1 * S3 * U1 ^ 2
  + (-48 : ℝ) * S * U ^ 5 * S2 ^ 2 * U1 ^ 2
  + (1 : ℝ) * S * U ^ 4 * S1 ^ 6
  + (15 : ℝ) * S * U ^ 4 * S1 ^ 4 * U1 ^ 2
  + (-48 : ℝ) * S * U ^ 4 * S1 ^ 4 * U2
  + (48 : ℝ) * S * U ^ 4 * S1 ^ 3 * S2 * U1
  + (-96 : ℝ) * S * U ^ 4 * S1 ^ 3 * U1 * U2
  + (-64 : ℝ) * S * U ^ 4 * S1 ^ 3 * U3
  + (96 : ℝ) * S * U ^ 4 * S1 ^ 2 * S2 * U1 ^ 2
  + (192 : ℝ) * S * U ^ 4 * S1 ^ 2 * S2 * U2
  + (64 : ℝ) * S * U ^ 4 * S1 ^ 2 * S3 * U1
  + (-72 : ℝ) * S * U ^ 4 * S1 ^ 2 * U1 ^ 2 * U2
  + (-64 : ℝ) * S * U ^ 4 * S1 ^ 2 * U1 * U3
  + (96 : ℝ) * S * U ^ 4 * S1 ^ 2 * U2 ^ 2
  + (-192 : ℝ) * S * U ^ 4 * S1 * S2 ^ 2 * U1
  + (72 : ℝ) * S * U ^ 4 * S1 * S2 * U1 ^ 3
  + (64 : ℝ) * S * U ^ 4 * S1 * S3 * U1 ^ 2
  + (-64 : ℝ) * S * U ^ 4 * S1 * U1 ^ 2 * U3
  + (192 : ℝ) * S * U ^ 4 * S1 * U1 * U2 ^ 2

/-- Part 8 of `RussellK`. -/
def RussellK8 (S U S1 S2 S3 U1 U2 U3 : ℝ) : ℝ :=
  (-96 : ℝ) * S * U ^ 4 * S2 ^ 2 * U1 ^ 2
  + (-192 : ℝ) * S * U ^ 4 * S2 * U1 ^ 2 * U2
  + (64 : ℝ) * S * U ^ 4 * S3 * U1 ^ 3
  + (26 : ℝ) * S * U ^ 3 * S1 ^ 5 * U1
  + (-4 : ℝ) * S * U ^ 3 * S1 ^ 4 * U1 ^ 2
  + (-24 : ℝ) * S * U ^ 3 * S1 ^ 4 * U2
  + (24 : ℝ) * S * U ^ 3 * S1 ^ 3 * S2 * U1
  + (12 : ℝ) * S * U ^ 3 * S1 ^ 3 * U1 ^ 3
  + (-96 : ℝ) * S * U ^ 3 * S1 ^ 3 * U1 * U2
  + (96 : ℝ) * S * U ^ 3 * S1 ^ 2 * S2 * U1 ^ 2
  + (18 : ℝ) * S * U ^ 3 * S1 ^ 2 * U1 ^ 4
  + (-144 : ℝ) * S * U ^ 3 * S1 ^ 2 * U1 ^ 2 * U2
  + (-32 : ℝ) * S * U ^ 3 * S1 ^ 2 * U1 * U3
  + (48 : ℝ) * S * U ^ 3 * S1 ^ 2 * U2 ^ 2
  + (144 : ℝ) * S * U ^ 3 * S1 * S2 * U1 ^ 3
  + (32 : ℝ) * S * U ^ 3 * S1 * S3 * U1 ^ 2
  + (-96 : ℝ) * S * U ^ 3 * S1 * U1 ^ 3 * U2
  + (-64 : ℝ) * S * U ^ 3 * S1 * U1 ^ 2 * U3
  + (192 : ℝ) * S * U ^ 3 * S1 * U1 * U2 ^ 2
  + (-48 : ℝ) * S * U ^ 3 * S2 ^ 2 * U1 ^ 2

/-- Part 9 of `RussellK`. -/
def RussellK9 (S U S1 S2 S3 U1 U2 U3 : ℝ) : ℝ :=
  (96 : ℝ) * S * U ^ 3 * S2 * U1 ^ 4
  + (-192 : ℝ) * S * U ^ 3 * S2 * U1 ^ 2 * U2
  + (64 : ℝ) * S * U ^ 3 * S3 * U1 ^ 3
  + (20 : ℝ) * S * U ^ 2 * S1 ^ 4 * U1 ^ 2
  + (32 : ℝ) * S * U ^ 2 * S1 ^ 3 * U1 ^ 3
  + (-7 : ℝ) * S * U ^ 2 * S1 ^ 2 * U1 ^ 4
  + (-72 : ℝ) * S * U ^ 2 * S1 ^ 2 * U1 ^ 2 * U2
  + (72 : ℝ) * S * U ^ 2 * S1 * S2 * U1 ^ 3
  + (12 : ℝ) * S * U ^ 2 * S1 * U1 ^ 5
  + (-96 : ℝ) * S * U ^ 2 * S1 * U1 ^ 3 * U2
  + (96 : ℝ) * S * U ^ 2 * S2 * U1 ^ 4
  + (3 : ℝ) * S * U ^ 2 * U1 ^ 6
  + (24 : ℝ) * S * U * S1 ^ 2 * U1 ^ 4
  + (6 : ℝ) * S * U * S1 * U1 ^ 5
  + (-2 : ℝ) * S * U * U1 ^ 6
  + (4 : ℝ) * S * U1 ^ 6
  + (32 : ℝ) * U ^ 6 * S1 ^ 3 * U3
  + (-96 : ℝ) * U ^ 6 * S1 ^ 2 * S2 * U2
  + (-32 : ℝ) * U ^ 6 * S1 ^ 2 * S3 * U1
  + (96 : ℝ) * U ^ 6 * S1 * S2 ^ 2 * U1

/-- Part 10 of `RussellK`. -/
def RussellK10 (S U S1 S2 S3 U1 U2 U3 : ℝ) : ℝ :=
  (3 : ℝ) * U ^ 5 * S1 ^ 6
  + (-6 : ℝ) * U ^ 5 * S1 ^ 5 * U1
  + (48 : ℝ) * U ^ 5 * S1 ^ 3 * U1 * U2
  + (64 : ℝ) * U ^ 5 * S1 ^ 3 * U3
  + (-48 : ℝ) * U ^ 5 * S1 ^ 2 * S2 * U1 ^ 2
  + (-192 : ℝ) * U ^ 5 * S1 ^ 2 * S2 * U2
  + (-64 : ℝ) * U ^ 5 * S1 ^ 2 * S3 * U1
  + (192 : ℝ) * U ^ 5 * S1 * S2 ^ 2 * U1
  + (32 : ℝ) * U ^ 5 * S1 * U1 ^ 2 * U3
  + (-96 : ℝ) * U ^ 5 * S1 * U1 * U2 ^ 2
  + (96 : ℝ) * U ^ 5 * S2 * U1 ^ 2 * U2
  + (-32 : ℝ) * U ^ 5 * S3 * U1 ^ 3
  + (-5 : ℝ) * U ^ 4 * S1 ^ 6
  + (2 : ℝ) * U ^ 4 * S1 ^ 5 * U1
  + (3 : ℝ) * U ^ 4 * S1 ^ 4 * U1 ^ 2
  + (-12 : ℝ) * U ^ 4 * S1 ^ 3 * U1 ^ 3
  + (96 : ℝ) * U ^ 4 * S1 ^ 3 * U1 * U2
  + (32 : ℝ) * U ^ 4 * S1 ^ 3 * U3
  + (-96 : ℝ) * U ^ 4 * S1 ^ 2 * S2 * U1 ^ 2
  + (-96 : ℝ) * U ^ 4 * S1 ^ 2 * S2 * U2

/-- Part 11 of `RussellK`. -/
def RussellK11 (S U S1 S2 S3 U1 U2 U3 : ℝ) : ℝ :=
  (-32 : ℝ) * U ^ 4 * S1 ^ 2 * S3 * U1
  + (96 : ℝ) * U ^ 4 * S1 * S2 ^ 2 * U1
  + (48 : ℝ) * U ^ 4 * S1 * U1 ^ 3 * U2
  + (64 : ℝ) * U ^ 4 * S1 * U1 ^ 2 * U3
  + (-192 : ℝ) * U ^ 4 * S1 * U1 * U2 ^ 2
  + (-48 : ℝ) * U ^ 4 * S2 * U1 ^ 4
  + (192 : ℝ) * U ^ 4 * S2 * U1 ^ 2 * U2
  + (-64 : ℝ) * U ^ 4 * S3 * U1 ^ 3
  + (-8 : ℝ) * U ^ 3 * S1 ^ 5 * U1
  + (-5 : ℝ) * U ^ 3 * S1 ^ 4 * U1 ^ 2
  + (4 : ℝ) * U ^ 3 * S1 ^ 3 * U1 ^ 3
  + (48 : ℝ) * U ^ 3 * S1 ^ 3 * U1 * U2
  + (-48 : ℝ) * U ^ 3 * S1 ^ 2 * S2 * U1 ^ 2
  + (-3 : ℝ) * U ^ 3 * S1 ^ 2 * U1 ^ 4
  + (-6 : ℝ) * U ^ 3 * S1 * U1 ^ 5
  + (96 : ℝ) * U ^ 3 * S1 * U1 ^ 3 * U2
  + (32 : ℝ) * U ^ 3 * S1 * U1 ^ 2 * U3
  + (-96 : ℝ) * U ^ 3 * S1 * U1 * U2 ^ 2
  + (-96 : ℝ) * U ^ 3 * S2 * U1 ^ 4
  + (96 : ℝ) * U ^ 3 * S2 * U1 ^ 2 * U2

/-- Part 12 of `RussellK`. -/
def RussellK12 (S U S1 S2 S3 U1 U2 U3 : ℝ) : ℝ :=
  (-32 : ℝ) * U ^ 3 * S3 * U1 ^ 3
  + (-16 : ℝ) * U ^ 2 * S1 ^ 3 * U1 ^ 3
  + (5 : ℝ) * U ^ 2 * S1 ^ 2 * U1 ^ 4
  + (2 : ℝ) * U ^ 2 * S1 * U1 ^ 5
  + (48 : ℝ) * U ^ 2 * S1 * U1 ^ 3 * U2
  + (-48 : ℝ) * U ^ 2 * S2 * U1 ^ 4
  + (-3 : ℝ) * U ^ 2 * U1 ^ 6
  + (-8 : ℝ) * U * S1 * U1 ^ 5
  + (5 : ℝ) * U * U1 ^ 6

/-- The generic polynomial `K` (exported from the symbolic reduction, 249 terms): with
`S = α+β`, `U = αβ` and `Sk, Uk` their `k`-th derivatives along a common parameter, the
pulled-back Gauss equation residual equals `-4096 d² (S²-4U)³ K (β-α) / den`. -/
def RussellK (S U S1 S2 S3 U1 U2 U3 : ℝ) : ℝ :=
  RussellK0 S U S1 S2 S3 U1 U2 U3 + RussellK1 S U S1 S2 S3 U1 U2 U3 + RussellK2 S U S1 S2 S3 U1 U2 U3 + RussellK3 S U S1 S2 S3 U1 U2 U3 + RussellK4 S U S1 S2 S3 U1 U2 U3 + RussellK5 S U S1 S2 S3 U1 U2 U3 + RussellK6 S U S1 S2 S3 U1 U2 U3 + RussellK7 S U S1 S2 S3 U1 U2 U3 + RussellK8 S U S1 S2 S3 U1 U2 U3 + RussellK9 S U S1 S2 S3 U1 U2 U3 + RussellK10 S U S1 S2 S3 U1 U2 U3 + RussellK11 S U S1 S2 S3 U1 U2 U3 + RussellK12 S U S1 S2 S3 U1 U2 U3

set_option maxHeartbeats 0 in
/-- `K` on the jets of `S = α+β`, `U = αβ` is `-(α-β)⁵` times the Schwarzian difference. -/
private theorem RussellK_jets (a0 a1 a2 a3 b0 b1 b2 b3 : ℝ) :
    RussellK (a0 + b0) (a0 * b0) (a1 + b1) (a2 + b2) (a3 + b3) (a1 * b0 + a0 * b1)
      (a2 * b0 + 2 * a1 * b1 + a0 * b2) (a3 * b0 + 3 * a2 * b1 + 3 * a1 * b2 + a0 * b3)
      = -(a0 - b0) ^ 5 * SchwarzE a0 a1 a2 a3 b0 b1 b2 b3 := by
  unfold RussellK RussellK0 RussellK1 RussellK2 RussellK3 RussellK4 RussellK5 RussellK6 RussellK7 RussellK8 RussellK9 RussellK10 RussellK11 RussellK12 SchwarzE
  ring

theorem schwarzE_of_K {a0 a1 a2 a3 b0 b1 b2 b3 : ℝ} (hab : a0 ≠ b0)
    (hK : RussellK (a0 + b0) (a0 * b0) (a1 + b1) (a2 + b2) (a3 + b3) (a1 * b0 + a0 * b1)
      (a2 * b0 + 2 * a1 * b1 + a0 * b2) (a3 * b0 + 3 * a2 * b1 + 3 * a1 * b2 + a0 * b3) = 0) :
    SchwarzE a0 a1 a2 a3 b0 b1 b2 b3 = 0 := by
  rw [RussellK_jets] at hK
  have h5 : (a0 - b0) ^ 5 ≠ 0 := pow_ne_zero 5 (sub_ne_zero.mpr hab)
  rcases mul_eq_zero.mp hK with h | h
  · exact absurd (neg_eq_zero.mp h) h5
  · exact h

/-- **Transformation from the Schwarzian identity.** Along a parametrised branch with
`β' ≠ 0`, `α'β' > 0` and `SchwarzE = 0`, the multiplier `N = √Q` with
`Q = d α(1-α)β'/(β(1-β)α')` satisfies `F(α) N = F(β)`, given the cusp limits at `t₀⁺`. -/
theorem transform_of_schwarz {t₀ t₁ d : ℝ} (hd : 0 < d) (α α1 α2 α3 β β1 β2 β3 : ℝ → ℝ)
    (hα : ∀ t ∈ Set.Ioo t₀ t₁, α t ∈ Set.Ioo (0 : ℝ) 1)
    (hβ : ∀ t ∈ Set.Ioo t₀ t₁, β t ∈ Set.Ioo (0 : ℝ) 1)
    (hα0d : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt α (α1 t) t)
    (hα1d : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt α1 (α2 t) t)
    (hα2d : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt α2 (α3 t) t)
    (hβ0d : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt β (β1 t) t)
    (hβ1d : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt β1 (β2 t) t)
    (hβ2d : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt β2 (β3 t) t)
    (hβ1 : ∀ t ∈ Set.Ioo t₀ t₁, β1 t ≠ 0)
    (hsgn : ∀ t ∈ Set.Ioo t₀ t₁, 0 < α1 t * β1 t)
    (hE : ∀ t ∈ Set.Ioo t₀ t₁,
      SchwarzE (α t) (α1 t) (α2 t) (α3 t) (β t) (β1 t) (β2 t) (β3 t) = 0)
    (hα0 : Tendsto α (𝓝[>] t₀) (𝓝 0)) (hβ0 : Tendsto β (𝓝[>] t₀) (𝓝 0))
    (hN0 : Tendsto (fun s => √(Qf d α α1 β β1 s)) (𝓝[>] t₀) (𝓝 1))
    (hM0 : Tendsto (fun s => β s * (1 - β s) *
        (Q1f d α α1 α2 β β1 β2 s / (2 * √(Qf d α α1 β β1 s))) / β1 s) (𝓝[>] t₀) (𝓝 0)) :
    ∀ t ∈ Set.Ioo t₀ t₁, F (α t) * √(Qf d α α1 β β1 t) = F (β t) := by
  have H := node_of_schwarz hd α α1 α2 α3 β β1 β2 β3 hα hβ hα0d hα1d hα2d hβ0d hβ1d hβ2d hβ1
    hsgn hE
  exact pullback_param hd α α1 β β1 (fun s => √(Qf d α α1 β β1 s))
    (fun s => Q1f d α α1 α2 β β1 β2 s / (2 * √(Qf d α α1 β β1 s)))
    hα hβ hα0d hβ0d hβ1 (fun t ht => (H t ht).1) (fun t ht => (H t ht).2.1)
    (fun t ht => (H t ht).2.2) hα0 hβ0 hN0 hM0

/-- Same conclusion from the Russell-curve certificate form: `K = 0` on the jets of
`S = α+β`, `U = αβ`, with `α ≠ β`. -/
theorem transform_of_K {t₀ t₁ d : ℝ} (hd : 0 < d) (α α1 α2 α3 β β1 β2 β3 : ℝ → ℝ)
    (hα : ∀ t ∈ Set.Ioo t₀ t₁, α t ∈ Set.Ioo (0 : ℝ) 1)
    (hβ : ∀ t ∈ Set.Ioo t₀ t₁, β t ∈ Set.Ioo (0 : ℝ) 1)
    (hα0d : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt α (α1 t) t)
    (hα1d : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt α1 (α2 t) t)
    (hα2d : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt α2 (α3 t) t)
    (hβ0d : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt β (β1 t) t)
    (hβ1d : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt β1 (β2 t) t)
    (hβ2d : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt β2 (β3 t) t)
    (hβ1 : ∀ t ∈ Set.Ioo t₀ t₁, β1 t ≠ 0)
    (hsgn : ∀ t ∈ Set.Ioo t₀ t₁, 0 < α1 t * β1 t)
    (hab : ∀ t ∈ Set.Ioo t₀ t₁, α t ≠ β t)
    (hK : ∀ t ∈ Set.Ioo t₀ t₁,
      RussellK (α t + β t) (α t * β t) (α1 t + β1 t) (α2 t + β2 t) (α3 t + β3 t)
        (α1 t * β t + α t * β1 t) (α2 t * β t + 2 * α1 t * β1 t + α t * β2 t)
        (α3 t * β t + 3 * α2 t * β1 t + 3 * α1 t * β2 t + α t * β3 t) = 0)
    (hα0 : Tendsto α (𝓝[>] t₀) (𝓝 0)) (hβ0 : Tendsto β (𝓝[>] t₀) (𝓝 0))
    (hN0 : Tendsto (fun s => √(Qf d α α1 β β1 s)) (𝓝[>] t₀) (𝓝 1))
    (hM0 : Tendsto (fun s => β s * (1 - β s) *
        (Q1f d α α1 α2 β β1 β2 s / (2 * √(Qf d α α1 β β1 s))) / β1 s) (𝓝[>] t₀) (𝓝 0)) :
    ∀ t ∈ Set.Ioo t₀ t₁, F (α t) * √(Qf d α α1 β β1 t) = F (β t) :=
  transform_of_schwarz hd α α1 α2 α3 β β1 β2 β3 hα hβ hα0d hα1d hα2d hβ0d hβ1d hβ2d hβ1 hsgn
    (fun t ht => schwarzE_of_K (hab t ht) (hK t ht)) hα0 hβ0 hN0 hM0


/-- Reparametrisation covariance: if `t = h(τ)`, the `τ`-jets come from the `t`-jets by the chain
rule (`h1, h2, h3` = first three derivatives of `h`), and the Schwarzian difference scales by
`h1 ^ 6`. -/
theorem schwarzE_reparam (a0 a1 a2 a3 b0 b1 b2 b3 h1 h2 h3 : ℝ) :
    SchwarzE a0 (h1 * a1) (h2 * a1 + h1 ^ 2 * a2) (h3 * a1 + 3 * h1 * h2 * a2 + h1 ^ 3 * a3)
      b0 (h1 * b1) (h2 * b1 + h1 ^ 2 * b2) (h3 * b1 + 3 * h1 * h2 * b2 + h1 ^ 3 * b3)
      = h1 ^ 6 * SchwarzE a0 a1 a2 a3 b0 b1 b2 b3 := by
  unfold SchwarzE
  ring

set_option maxHeartbeats 0 in
/-- The same covariance for `K` in the `(S, U)`-jets: `K = 0` along one parametrisation of a branch
iff along any other with `h1 ≠ 0` (e.g. the flow of the tangent field `P_v ∂_u - P_u ∂_v` versus
the graph parameter `v`). -/
theorem RussellK_reparam (S U S1 S2 S3 U1 U2 U3 h1 h2 h3 : ℝ) :
    RussellK S U (h1 * S1) (h2 * S1 + h1 ^ 2 * S2) (h3 * S1 + 3 * h1 * h2 * S2 + h1 ^ 3 * S3)
      (h1 * U1) (h2 * U1 + h1 ^ 2 * U2) (h3 * U1 + 3 * h1 * h2 * U2 + h1 ^ 3 * U3)
      = h1 ^ 6 * RussellK S U S1 S2 S3 U1 U2 U3 := by
  unfold RussellK RussellK0 RussellK1 RussellK2 RussellK3 RussellK4 RussellK5 RussellK6 RussellK7 RussellK8 RussellK9 RussellK10 RussellK11 RussellK12
  ring

end Legendre14
