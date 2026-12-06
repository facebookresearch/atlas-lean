/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Comparison for scalar Riccati inequalities

A scalar Riccati inequality is a differential inequality of the form `u' + u ^ 2 + s ≤ 0` (or
`≥ 0`) for a real function `u`. This file compares two functions `u`, `v` on an open interval
`(a, b)` with `u' + u ^ 2 ≤ v' + v ^ 2`.

## Main results

* `riccati_le_of_eventually_sub_lt`: let `u` and `v` be differentiable on `(a, b)` with
  `u' + u ^ 2 ≤ v' + v ^ 2` there. If `v` is bounded below near `a⁺` and `u - v` has nonpositive
  upper limit at `a⁺`, then `u ≤ v` on `(a, b)`. The hypotheses only concern `(a, b)` and the
  behaviour as `t → a⁺`, so `u` and `v` may be unbounded near `a`.
* `riccati_le_of_tendsto_sub`: the same when `u - v` tends to a nonpositive limit at `a⁺`.
* `riccati_le_of_le_left`: the same when `u` and `v` are continuous at `a` from the right with
  `u a ≤ v a`, the conclusion then holding on `[a, b)`.

`MathlibExt.Geometry.AlexandrovGeometry.ModelRiccati` applies these results to the model solution
`cs_κ / sn_κ`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer, 2018, Theorem 11.6 (in
  dimension one).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Filter Topology

section Comparison

variable {u v u' v' : ℝ → ℝ} {a b : ℝ}

/-- Along an interval where `w = u - v > 0` and `v ≥ -M`, the function `t ↦ exp (-2 M t) w t` is
antitone, when `u' + u ^ 2 ≤ v' + v ^ 2`. -/
private theorem exp_mul_sub_le_of_pos {M s t₀ : ℝ} (hst : s ≤ t₀)
    (hsub : Icc s t₀ ⊆ Ioo a b) (hu : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t)
    (hv : ∀ t ∈ Ioo a b, HasDerivAt v (v' t) t)
    (huv : ∀ t ∈ Ioo a b, u' t + u t ^ 2 ≤ v' t + v t ^ 2) (hvM : ∀ t ∈ Icc s t₀, -M ≤ v t)
    (hpos : ∀ t ∈ Ioo s t₀, 0 < u t - v t) :
    Real.exp (-(2 * M) * (t₀ - s)) * (u t₀ - v t₀) ≤ u s - v s := by
  set g : ℝ → ℝ := fun t ↦ Real.exp (-(2 * M) * t) * (u t - v t)
  have hg : ∀ t ∈ Icc s t₀, HasDerivAt g (Real.exp (-(2 * M) * t) * (-(2 * M)) * (u t - v t) +
      Real.exp (-(2 * M) * t) * (u' t - v' t)) t := fun t ht ↦ by
    have he : HasDerivAt (fun t ↦ Real.exp (-(2 * M) * t)) (Real.exp (-(2 * M) * t) * (-(2 * M)))
        t := by
      simpa using ((hasDerivAt_id t).const_mul (-(2 * M))).exp
    exact he.mul ((hu t (hsub ht)).sub (hv t (hsub ht)))
  have hanti : AntitoneOn g (Icc s t₀) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t₀)
      (f' := fun t ↦ Real.exp (-(2 * M) * t) * (-(2 * M)) * (u t - v t) +
        Real.exp (-(2 * M) * t) * (u' t - v' t))
      (fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt) (fun t ht ↦ ?_) fun t ht ↦ ?_
    · rw [interior_Icc] at ht ⊢
      exact (hg t (Ioo_subset_Icc_self ht)).hasDerivWithinAt
    · rw [interior_Icc] at ht
      have hw := hpos t ht
      have h1 := huv t (hsub (Ioo_subset_Icc_self ht))
      have h2 := hvM t (Ioo_subset_Icc_self ht)
      have hd : u' t - v' t - 2 * M * (u t - v t) ≤ 0 := by nlinarith
      have hexp := Real.exp_pos (-(2 * M) * t)
      nlinarith
  have h := hanti ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  simp only [g] at h
  have hexp : Real.exp (-(2 * M) * (t₀ - s)) =
      Real.exp (-(2 * M) * t₀) / Real.exp (-(2 * M) * s) := by
    rw [← Real.exp_sub]; ring_nf
  rw [hexp, div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _)]
  linarith

/-- A function continuous on `(a, b)` and bounded below near `a⁺` is bounded below on each
`(a, c]` with `c ∈ (a, b)`. -/
private theorem exists_lowerBound_Ioc (hv : ∀ t ∈ Ioo a b, HasDerivAt v (v' t) t)
    (hbdd : ∃ m, ∀ᶠ t in 𝓝[>] a, m ≤ v t) {c : ℝ} (hc : c ∈ Ioo a b) :
    ∃ m, ∀ t ∈ Ioc a c, m ≤ v t := by
  obtain ⟨m, hm⟩ := hbdd
  obtain ⟨d, hd, hdm⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hm
  set e := (a + min d c) / 2
  have hae : a < e := by have := lt_min hd hc.1; simp only [e]; linarith
  have hec : e ≤ c := by have := min_le_right d c; simp only [e]; linarith [hc.1]
  have hed : e < d := by have := lt_min hd hc.1; have := min_le_left d c; simp only [e]; linarith
  have hcont : ContinuousOn v (Icc e c) := fun t ht ↦
    (hv t ⟨hae.trans_le ht.1, ht.2.trans_lt hc.2⟩).continuousAt.continuousWithinAt
  obtain ⟨m', hm'⟩ := isCompact_Icc.bddBelow_image hcont
  refine ⟨min m m', fun t ht ↦ ?_⟩
  rcases lt_or_ge t e with hte | hte
  · exact (min_le_left _ _).trans (hdm ⟨ht.1, hte.trans hed⟩)
  · exact (min_le_right _ _).trans (hm' ⟨t, ⟨hte, ht.2⟩, rfl⟩)

/-- **Scalar Riccati comparison.** Let `u` and `v` be differentiable on `(a, b)` with
`u' + u ^ 2 ≤ v' + v ^ 2` there. Suppose `v` is bounded below near `a⁺`, and that `u - v` has
nonpositive upper limit at `a⁺`: for every `ε > 0`, `u t - v t < ε` for `t` close enough to `a` on
the right. Then `u ≤ v` on `(a, b)`. -/
theorem riccati_le_of_eventually_sub_lt (hu : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t)
    (hv : ∀ t ∈ Ioo a b, HasDerivAt v (v' t) t)
    (huv : ∀ t ∈ Ioo a b, u' t + u t ^ 2 ≤ v' t + v t ^ 2)
    (hbdd : ∃ m, ∀ᶠ t in 𝓝[>] a, m ≤ v t)
    (hlim : ∀ ε > 0, ∀ᶠ t in 𝓝[>] a, u t - v t < ε) :
    ∀ t ∈ Ioo a b, u t ≤ v t := by
  intro t₀ ht₀
  by_contra hlt
  have hw₀ : 0 < u t₀ - v t₀ := by linarith [not_le.mp hlt]
  obtain ⟨m, hm⟩ := exists_lowerBound_Ioc hv hbdd ht₀
  set M := max (-m) 0
  have hM : 0 ≤ M := le_max_right _ _
  have hvM : ∀ t ∈ Ioc a t₀, -M ≤ v t := fun t ht ↦
    le_trans (neg_le.mpr (le_max_left _ _)) (hm t ht)
  set δ := Real.exp (-(2 * M) * (t₀ - a)) * (u t₀ - v t₀)
  have hδ : 0 < δ := mul_pos (Real.exp_pos _) hw₀
  obtain ⟨a', hwa', ha'⟩ := ((hlim δ hδ).and (Ioo_mem_nhdsGT ht₀.1)).exists
  have hsub : ∀ s ∈ Icc a' t₀, Icc s t₀ ⊆ Ioo a b := fun s hs x hx ↦
    ⟨ha'.1.trans_le (hs.1.trans hx.1), hx.2.trans_lt ht₀.2⟩
  have hvM' : ∀ s ∈ Icc a' t₀, ∀ t ∈ Icc s t₀, -M ≤ v t := fun s hs t ht ↦
    hvM t ⟨ha'.1.trans_le (hs.1.trans ht.1), ht.2⟩
  have hcont : ContinuousOn (fun t ↦ u t - v t) (Icc a' t₀) := fun t ht ↦
    ((hu t (hsub a' ⟨le_rfl, ha'.2.le⟩ ht)).continuousAt.sub
      (hv t (hsub a' ⟨le_rfl, ha'.2.le⟩ ht)).continuousAt).continuousWithinAt
  set S := {t ∈ Icc a' t₀ | u t - v t ≤ 0}
  rcases S.eq_empty_or_nonempty with hS | hS
  · -- `u - v > 0` on all of `[a', t₀]`
    have hpos : ∀ t ∈ Ioo a' t₀, 0 < u t - v t := fun t ht ↦ by
      by_contra h
      exact (Set.eq_empty_iff_forall_notMem.mp hS) t ⟨Ioo_subset_Icc_self ht, not_lt.mp h⟩
    have h := exp_mul_sub_le_of_pos ha'.2.le (hsub a' ⟨le_rfl, ha'.2.le⟩) hu hv huv
      (hvM' a' ⟨le_rfl, ha'.2.le⟩) hpos
    have hexp : Real.exp (-(2 * M) * (t₀ - a)) ≤ Real.exp (-(2 * M) * (t₀ - a')) :=
      Real.exp_le_exp.mpr (by nlinarith [ha'.1])
    have : δ ≤ u a' - v a' :=
      (mul_le_mul_of_nonneg_right hexp hw₀.le).trans h
    linarith
  · -- the last point `s` of `[a', t₀]` where `u - v ≤ 0`
    have hSc : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hSb : BddAbove S := ⟨t₀, fun t ht ↦ ht.1.2⟩
    set s := sSup S
    have hs : s ∈ S := hSc.csSup_mem hS hSb
    have hpos : ∀ t ∈ Ioo s t₀, 0 < u t - v t := fun t ht ↦ by
      by_contra h
      have : t ≤ s := le_csSup hSb ⟨⟨hs.1.1.trans ht.1.le, ht.2.le⟩, not_lt.mp h⟩
      linarith [ht.1]
    have h := exp_mul_sub_le_of_pos hs.1.2 (hsub s hs.1) hu hv huv (hvM' s hs.1) hpos
    have := mul_pos (Real.exp_pos (-(2 * M) * (t₀ - s))) hw₀
    linarith [hs.2]

/-- **Scalar Riccati comparison, limit form.** Let `u` and `v` be differentiable on `(a, b)` with
`u' + u ^ 2 ≤ v' + v ^ 2` there, and let `v` be bounded below near `a⁺`. If `u - v` tends to
`L ≤ 0` at `a⁺`, then `u ≤ v` on `(a, b)`. -/
theorem riccati_le_of_tendsto_sub {L : ℝ} (hu : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t)
    (hv : ∀ t ∈ Ioo a b, HasDerivAt v (v' t) t)
    (huv : ∀ t ∈ Ioo a b, u' t + u t ^ 2 ≤ v' t + v t ^ 2)
    (hbdd : ∃ m, ∀ᶠ t in 𝓝[>] a, m ≤ v t)
    (hlim : Tendsto (fun t ↦ u t - v t) (𝓝[>] a) (𝓝 L)) (hL : L ≤ 0) :
    ∀ t ∈ Ioo a b, u t ≤ v t :=
  riccati_le_of_eventually_sub_lt hu hv huv hbdd fun _ hε ↦
    hlim.eventually (Iio_mem_nhds (hL.trans_lt hε))

/-- **Scalar Riccati comparison from a regular point.** Let `u` and `v` be differentiable on
`(a, b)` with `u' + u ^ 2 ≤ v' + v ^ 2` there, and continuous at `a` from the right. If
`u a ≤ v a`, then `u ≤ v` on `[a, b)`. -/
theorem riccati_le_of_le_left (huc : ContinuousWithinAt u (Ici a) a)
    (hvc : ContinuousWithinAt v (Ici a) a) (hu : ∀ t ∈ Ioo a b, HasDerivAt u (u' t) t)
    (hv : ∀ t ∈ Ioo a b, HasDerivAt v (v' t) t)
    (huv : ∀ t ∈ Ioo a b, u' t + u t ^ 2 ≤ v' t + v t ^ 2) (ha : u a ≤ v a) :
    ∀ t ∈ Ico a b, u t ≤ v t := by
  intro t ht
  rcases ht.1.eq_or_lt with rfl | hat
  · exact ha
  have hle : 𝓝[>] a ≤ 𝓝[Ici a] a := nhdsWithin_mono _ Ioi_subset_Ici_self
  refine riccati_le_of_tendsto_sub (L := u a - v a) hu hv huv ⟨v a - 1, ?_⟩
    ((huc.sub hvc).tendsto.mono_left hle) (sub_nonpos.mpr ha) t ⟨hat, ht.2⟩
  exact (hvc.tendsto.mono_left hle).eventually (Ici_mem_nhds (by linarith))

end Comparison
