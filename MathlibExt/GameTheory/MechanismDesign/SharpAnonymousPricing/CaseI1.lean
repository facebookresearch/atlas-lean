/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Hull
public import Mathlib.Analysis.Convex.Continuous

@[expose] public section

/-! # Case I.1, first bullet: from non-linearity to a feasible raise

* `exists_supportIntercept_gt`: a continuous concave curve that is not affine on `[0, Q]` has a
  supporting line at some `q₀ ∈ (0, Q)` meeting the axis strictly above `r(0)`.
* `lt_price_of_supportIntercept_pos`: such a `q₀ < Q`, with `Q` selling at `β`, gives
  `β < r(q₀)/q₀`, so the raise only touches prices strictly above `β`.
* `lemma2Shape_hull`: for `r(0) < c ≤ supportIntercept r q₀` with `q₀ < a`, the raised curve
  `hull r c` again has the Lemma 2 shape with the same monopoly quantile `a`. -/

open MeasureTheory Set Filter Topology
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

variable {r : ℝ → ℝ}

/-! ## A supporting point away from a linear segment

`affine_of_supportIntercept_le`, `exists_supportIntercept_gt` and
`lt_price_of_supportIntercept_pos` are the public `RevenueCurveLaw` versions (`HullRaise`). -/

/-! ## The raised curve keeps the Lemma 2 shape -/

section Shape

variable {a c q₀ : ℝ} (h : Lemma2Shape r a)
include h

lemma continuousOn_hull (hq₀ : q₀ ∈ Ioo (0 : ℝ) 1) (hcr : r 0 < c)
    (hint : c ≤ supportIntercept r q₀) : ContinuousOn (hull r c) (Icc 0 1) :=
  continuousOn_interceptHull h.concave h.cont h.zero_nonneg h.pos h.lt_one h.mono h.lin hq₀ hcr hint

/- On the linear part (from `a` on) the supporting-line intercept is `r(a)/(1-a)`. -/
lemma supportIntercept_linear {q : ℝ} (hq : q ∈ Ico a 1) :
    supportIntercept r q = r a / (1 - a) :=
  supportIntercept_eq_of_linear h.concave h.cont h.zero_nonneg h.pos h.lt_one h.mono h.lin hq

/-- **Intercept-hull raise preserves Lemma 2 shape.** Given `Lemma2Shape r a`, `q₀ ∈ (0, 1)`, `r
0 < c ≤ supportIntercept r q₀`, and `c ≤ r a`, we have `Lemma2Shape (hull r c) a`. -/
theorem lemma2Shape_hull (hq₀ : q₀ ∈ Ioo (0 : ℝ) 1) (hcr : r 0 < c)
    (hint : c ≤ supportIntercept r q₀) (hca : c ≤ r a) : Lemma2Shape (hull r c) a := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := interceptHull_shape h.concave h.cont h.zero_nonneg h.pos
    h.lt_one h.mono h.lin hq₀ hcr hint hca
  exact ⟨h1, h2, h3, h.pos, h.lt_one, h4, h5⟩

end Shape

/-! ## The first bullet at the level of instances -/

lemma apCurve_congr {N : ℕ} {rr ss : Fin N → ℝ → ℝ} {p : ℝ}
    (h : ∀ i, sellQuantile (ss i) p = sellQuantile (rr i) p) : apCurve ss p = apCurve rr p := by
  unfold apCurve; simp only [h]

/-- **Feasible intercept raise below a strict supporting-line cutoff.** For `N` buyers with
curves `rr i` continuous on `[0, 1]` and `0 ≤ rr i 0`, buyer `k` having `Lemma2Shape (rr k) a`,
`q₀ ∈ (0, 1)` with `rr k 0 < supportIntercept (rr k) q₀`, `rr k 0 < rr k a`, `1 < β < rr k q₀ /
q₀`, `apCurve rr p ≤ 1` for all `p > 1`, `apCurve rr p < 1` for all `p > β`, and `∑ i, rr i 0 <
1`: there exists `c > rr k 0` such that `apCurve (Function.update rr k (hull (rr k) c)) p ≤ 1`
for all `p > 1` and `Lemma2Shape (hull (rr k) c) a`.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, *Tight Approximation Ratio of Anonymous
Pricing*, Proc. 51st STOC (2019), pp. 674–685; arXiv:1811.00763v1, §4.3 (Case I.1, first
bullet). -/
theorem bullet1 {N : ℕ} {rr : Fin N → ℝ → ℝ} (hc : ∀ i, ContinuousOn (rr i) (Icc 0 1))
    (h0 : ∀ i, 0 ≤ rr i 0) {k : Fin N} {a : ℝ} (hk : Lemma2Shape (rr k) a) {q₀ β : ℝ}
    (hq₀ : q₀ ∈ Ioo (0 : ℝ) 1) (hint : rr k 0 < supportIntercept (rr k) q₀)
    (hra : rr k 0 < rr k a) (hβ : 1 < β) (hβv : β < rr k q₀ / q₀)
    (hfeas : ∀ p > 1, apCurve rr p ≤ 1) (hstrict : ∀ p > β, apCurve rr p < 1)
    (htail : ∑ i, rr i 0 < 1) :
    ∃ c > rr k 0, (∀ p > 1, apCurve (Function.update rr k (hull (rr k) c)) p ≤ 1) ∧
      Lemma2Shape (hull (rr k) c) a := by
  set Δ₀ := min (supportIntercept (rr k) q₀ - rr k 0) (rr k a - rr k 0)
  have hΔ₀ : 0 < Δ₀ := lt_min (by linarith) (by linarith)
  set good : ℝ → Prop := fun Δ => 0 < Δ ∧ Δ ≤ Δ₀
  have hgood : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), good Δ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds hΔ₀)] with Δ h1 h2
    exact ⟨h1, h2.le⟩
  have hintΔ : ∀ {Δ}, good Δ → rr k 0 + Δ ≤ supportIntercept (rr k) q₀ := fun hΔ => by
    linarith [hΔ.2, min_le_left (supportIntercept (rr k) q₀ - rr k 0) (rr k a - rr k 0)]
  have hcaΔ : ∀ {Δ}, good Δ → rr k 0 + Δ ≤ rr k a := fun hΔ => by
    linarith [hΔ.2, min_le_right (supportIntercept (rr k) q₀ - rr k 0) (rr k a - rr k 0)]
  classical
  set R : ℝ → Fin N → ℝ → ℝ := fun Δ =>
    if good Δ then Function.update rr k (hull (rr k) (rr k 0 + Δ)) else rr
  have hRgood : ∀ {Δ}, good Δ → R Δ = Function.update rr k (hull (rr k) (rr k 0 + Δ)) :=
    fun hΔ => ite_eq_left hΔ
  set v₀ := rr k q₀ / q₀
  have hv₀ : 0 < v₀ := by linarith
  -- uniform convergence
  have hR : ∀ i, ∀ ε > 0, ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1, |R Δ i q - rr i q| < ε := by
    intro i ε hε
    filter_upwards [hgood, nhdsWithin_le_nhds (gt_mem_nhds hε)] with Δ hΔ hΔε q hq
    rw [hRgood hΔ]
    by_cases hik : i = k
    · subst hik
      rw [Function.update_self]
      have h1 := le_hull (c := rr i 0 + Δ) (hc i) hq
      have h2 := hull_le_add hk (c := rr i 0 + Δ) (by linarith [hΔ.1]) hq
      rw [abs_lt]; constructor <;> linarith
    · rw [Function.update_of_ne hik]; simpa using hε
  have hR0 : ∀ Δ i, 0 ≤ R Δ i 0 := by
    intro Δ i
    by_cases hΔ : good Δ
    · rw [hRgood hΔ]
      by_cases hik : i = k
      · subst hik; rw [Function.update_self]
        exact (h0 i).trans (le_hull (hc i) ⟨le_rfl, zero_le_one⟩)
      · rw [Function.update_of_ne hik]; exact h0 i
    · simp only [R, ite_eq_right hΔ]; exact h0 i
  have hRc : ∀ Δ i, ContinuousOn (R Δ i) (Icc 0 1) := by
    intro Δ i
    by_cases hΔ : good Δ
    · rw [hRgood hΔ]
      by_cases hik : i = k
      · subst hik; rw [Function.update_self]
        exact continuousOn_hull hk hq₀ (by linarith [hΔ.1]) (hintΔ hΔ)
      · rw [Function.update_of_ne hik]; exact hc i
    · simp only [R, ite_eq_right hΔ]; exact hc i
  -- locality: prices up to `v₀` are unaffected
  have hloc : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), ∀ p, 1 < p → p ≤ v₀ → apCurve (R Δ) p ≤ 1 := by
    filter_upwards [hgood] with Δ hΔ p hp hpv
    rw [hRgood hΔ]
    refine (le_of_eq (apCurve_congr fun i => ?_)).trans (hfeas p hp)
    by_cases hik : i = k
    · subst hik
      rw [Function.update_self]
      have hsell : q₀ ≤ sellQuantile (rr i) p := by
        refine le_csSup (bddAbove_sellSet p) ⟨⟨hq₀.1.le, hq₀.2.le⟩, ?_⟩
        have := mul_le_mul_of_nonneg_right hpv hq₀.1.le
        simp only [v₀] at this
        rwa [div_mul_cancel₀ _ hq₀.1.ne'] at this
      exact sellQuantile_eq_of_eqOn_tail (h0 i) (fun q hq => le_hull (hc i) hq)
        (fun q hq => hull_eq_of_intercept_le hk hq₀ (hintΔ hΔ) hq) hsell
    · rw [Function.update_of_ne hik]
  have hev := eventually_raise_feasible hc h0 htail hv₀
    (fun p hp => hstrict p (lt_of_lt_of_le hβv hp)) hR hR0 hRc hloc
  obtain ⟨Δ, hΔ, hfΔ⟩ := (hgood.and hev).exists
  refine ⟨rr k 0 + Δ, by linarith [hΔ.1], fun p hp => ?_,
    lemma2Shape_hull hk hq₀ (by linarith [hΔ.1]) (hintΔ hΔ) (hcaΔ hΔ)⟩
  have := hfΔ p hp
  rwa [hRgood hΔ] at this

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
