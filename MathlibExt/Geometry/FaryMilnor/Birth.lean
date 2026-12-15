/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.FaryMilnor.Defs
import MathlibExt.Geometry.PlaneCurves
import MathlibExt.Geometry.RotationIndex

/-!
# A third maximum from a tangent great circle

If every unit direction in which the height of a smooth knot is nonconstant has at least two
strict local maxima, then some nonempty open set of directions has at least three
(`MathlibExt.Geometry.FaryMilnor.exists_isOpen_three_le_maxCount`).

## Proof

A *bump* of a real function `f` is a triple `c < a < d` with `f c < f a` and `f d < f a`. A
bump of an analytic function contains a strict local maximum, and the bumps of a height `⟪v, r⟫`
persist for all directions near `v`, so it suffices to find one direction whose height has three
bumps in disjoint windows of one period.

Let `t₀` be a time at which `‖r t‖` is maximal, so that `⟪r, r'⟫ = 0` and
`⟪r, r''⟫ + ‖r'‖² ≤ 0` at `t₀`, and let `B` be a unit vector orthogonal to `r'(t₀)` and
`r''(t₀)`.

* If the height `⟪B, r⟫` is not constant, `t₀` is a degenerate critical point of `⟪±B, r⟫`. A
  strict local maximum of one of them splits into two maxima when the direction is tilted along
  `-r(t₀)`; a critical point that is neither a strict local maximum nor a local minimum gives
  birth to a new maximum when the direction is tilted along `±r'(t₀)`. Since the height is
  analytic and not constant, these cases are exhaustive, and the two maxima that every height
  has persist in other windows.
* If `⟪B, r⟫` is constant, the curve is planar. If a continuous tangent angle `α` of the curve has
  a local extremum, the height in the in-plane normal direction there is monotone near its
  critical point and a maximum is born as before. Otherwise `α` is strictly monotone and, by the
  rotation index theorem `MathlibExt.Geometry.RotationIndex.angle_add_period_sub`, it changes by
  exactly `±2π` over a period, so the height in an in-plane direction has at most one strict
  local maximum in a period, contradicting the hypothesis.

## References

* J. Milnor, *On the total curvature of knots*, Ann. of Math. (2) 52 (1950) 248–257.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped Real ContDiff
open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem

namespace MathlibExt.Geometry.FaryMilnor

namespace Birth

variable {r : ℝ → Space}

/-! ### Bumps of a height -/

/-- A real function `f` has a **bump** on `(c, d)` with peak `a` when `c < a < d`, `f c < f a`
and `f d < f a`. -/
private def IsBump (f : ℝ → ℝ) (c a d : ℝ) : Prop :=
  c < a ∧ a < d ∧ f c < f a ∧ f d < f a

/-- A real function `f` has **three bumps in a period** when it has bumps on three intervals
`(c₁, d₁)`, `(c₂, d₂)`, `(c₃, d₃)` with `d₁ ≤ c₂`, `d₂ ≤ c₃` and `d₃ ≤ c₁ + 2π`. -/
private def HasThreeBumps (f : ℝ → ℝ) : Prop :=
  ∃ c₁ a₁ d₁ c₂ a₂ d₂ c₃ a₃ d₃ : ℝ, IsBump f c₁ a₁ d₁ ∧ d₁ ≤ c₂ ∧ IsBump f c₂ a₂ d₂ ∧
    d₂ ≤ c₃ ∧ IsBump f c₃ a₃ d₃ ∧ d₃ ≤ c₁ + period

/-- The height in the direction `a v` is `a` times the height in the direction `v`. -/
private theorem height_smul (r : ℝ → Space) (a : ℝ) (v : Space) (t : ℝ) :
    height r (a • v) t = a * height r v t := by
  simp [height, real_inner_smul_left]

/-- The height in a sum of directions is the sum of the heights. -/
private theorem height_add (r : ℝ → Space) (v w : Space) (t : ℝ) :
    height r (v + w) t = height r v t + height r w t := by
  simp [height, inner_add_left]

/-- The height in the opposite direction is the opposite of the height. -/
private theorem height_neg (r : ℝ → Space) (v : Space) (t : ℝ) :
    height r (-v) t = -height r v t := by
  simp [height, inner_neg_left]

/-- A real function, analytic on `ℝ`, that takes the value `f t` at points arbitrarily close to
but distinct from `t` is constant. -/
private theorem eq_of_frequently_eq {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ) {t : ℝ}
    (h : ∃ᶠ s in 𝓝[≠] t, f s = f t) (x : ℝ) : f x = f t := by
  have hev : f =ᶠ[𝓝 t] fun _ => f t :=
    ((hf t (mem_univ t)).frequently_eq_iff_eventually_eq analyticAt_const).1 h
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hf
    (fun _ _ => analyticAt_const) isPreconnected_univ (mem_univ t) hev (mem_univ x)

/-- A bump of a real function that is analytic on `ℝ` contains a strict local maximum. -/
private theorem IsBump.exists_isStrictLocalMaxAt {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    {c a d : ℝ} (h : IsBump f c a d) : ∃ t ∈ Ioo c d, IsStrictLocalMaxAt f t := by
  obtain ⟨hca, had, hc, hd⟩ := h
  have hcont : Continuous f :=
    continuous_iff_continuousAt.2 fun x => (hf x (mem_univ x)).continuousAt
  obtain ⟨t, ht, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 (hca.trans had).le) hcont.continuousOn
  have hat : f a ≤ f t := hmax ⟨hca.le, had.le⟩
  have htc : t ≠ c := by rintro rfl; linarith
  have htd : t ≠ d := by rintro rfl; linarith
  have ht' : t ∈ Ioo c d := ⟨lt_of_le_of_ne ht.1 (Ne.symm htc), lt_of_le_of_ne ht.2 htd⟩
  refine ⟨t, ht', ?_⟩
  have hloc : ∀ᶠ s in 𝓝 t, f s ≤ f t := by
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with s hs using hmax (Ioo_subset_Icc_self hs)
  by_contra hns
  rw [IsStrictLocalMaxAt, not_eventually] at hns
  have hfr : ∃ᶠ s in 𝓝[≠] t, f s = f t :=
    (hns.and_eventually (nhdsWithin_le_nhds hloc)).mono fun s hs =>
      le_antisymm hs.2 (not_lt.1 hs.1)
  have := eq_of_frequently_eq hf hfr c
  linarith

/-- A strict local maximum of a function invariant under the translation by `c` is carried to a
strict local maximum by that translation. -/
private theorem IsStrictLocalMaxAt.add_of_forall {f : ℝ → ℝ} {c t : ℝ} (hc : ∀ x, f (x + c) = f x)
    (h : IsStrictLocalMaxAt f t) : IsStrictLocalMaxAt f (t + c) := by
  unfold IsStrictLocalMaxAt at h ⊢
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h ⊢
  obtain ⟨ε, hε, hε'⟩ := h
  refine ⟨ε, hε, fun y hy hyne => ?_⟩
  have h1 : dist (y - c) t < ε := by
    rw [Real.dist_eq] at hy ⊢; rwa [show y - c - t = y - (t + c) by ring]
  have h2 : y - c ∈ ({t}ᶜ : Set ℝ) := fun h => hyne (by
    simp only [mem_singleton_iff] at h ⊢; linarith)
  have := hε' h1 h2
  rw [hc t, show y = y - c + c by ring, hc]
  exact this

/-- If a `2π`-periodic function, analytic on `ℝ`, has three bumps in a period, then it has at
least three strict local maxima in `[0, 2π)`. -/
private theorem HasThreeBumps.three_le_encard {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (hper : Function.Periodic f period) (h : HasThreeBumps f) :
    3 ≤ {t ∈ Ico (0 : ℝ) period | IsStrictLocalMaxAt f t}.encard := by
  obtain ⟨c₁, a₁, d₁, c₂, a₂, d₂, c₃, a₃, d₃, h₁, h12, h₂, h23, h₃, h31⟩ := h
  obtain ⟨t₁, ht₁, m₁⟩ := h₁.exists_isStrictLocalMaxAt hf
  obtain ⟨t₂, ht₂, m₂⟩ := h₂.exists_isStrictLocalMaxAt hf
  obtain ⟨t₃, ht₃, m₃⟩ := h₃.exists_isStrictLocalMaxAt hf
  have hp := period_pos
  set S := {t ∈ Ico (0 : ℝ) period | IsStrictLocalMaxAt f t}
  have hmem : ∀ t, IsStrictLocalMaxAt f t → toIcoMod hp 0 t ∈ S := by
    intro t ht
    refine ⟨toIcoMod_mem_Ico' hp t, ?_⟩
    rw [← self_sub_toIcoDiv_zsmul, sub_eq_add_neg]
    exact IsStrictLocalMaxAt.add_of_forall (fun x => by rw [← sub_eq_add_neg, hper.sub_zsmul_eq])
      ht
  have hne : ∀ s t, s < t → t < s + period → toIcoMod hp 0 s ≠ toIcoMod hp 0 t := by
    intro s t hst hts he
    obtain ⟨n, hn⟩ := (toIcoMod_eq_toIcoMod hp).1 he
    rw [zsmul_eq_mul] at hn
    have h1 : (0 : ℝ) < n := by
      by_contra h; push Not at h; nlinarith
    have h2 : (n : ℝ) < 1 := by
      by_contra h; push Not at h; nlinarith
    have : (0 : ℤ) < n := by exact_mod_cast h1
    have : n < (1 : ℤ) := by exact_mod_cast h2
    omega
  have e12 := hne t₁ t₂ (by linarith [ht₁.2, ht₂.1]) (by linarith [ht₂.2, ht₁.1, ht₃.1, ht₃.2])
  have e13 := hne t₁ t₃ (by linarith [ht₁.2, ht₂.1, ht₂.2, ht₃.1])
    (by linarith [ht₃.2, ht₁.1])
  have e23 := hne t₂ t₃ (by linarith [ht₂.2, ht₃.1])
    (by linarith [ht₃.2, ht₁.1, ht₁.2, ht₂.1])
  have hsub : ({toIcoMod hp 0 t₁, toIcoMod hp 0 t₂, toIcoMod hp 0 t₃} : Set ℝ) ⊆ S := by
    rintro x (rfl | rfl | rfl)
    exacts [hmem _ m₁, hmem _ m₂, hmem _ m₃]
  refine le_trans (le_of_eq ?_) (encard_le_encard hsub)
  rw [encard_insert_of_notMem (by simp only [mem_insert_iff, mem_singleton_iff]; tauto),
    encard_pair e23]
  rfl

/-- If the height of a smooth knot in a nonzero direction `v` has three bumps in a period, then
some nonempty open set of unit directions has at least three strict local maxima of the height
in `[0, 2π)`. -/
private theorem exists_isOpen_of_hasThreeBumps (hr : IsSmoothKnot r) {v : Space}
    (hv : v ≠ 0) (h : HasThreeBumps (height r v)) :
    ∃ U : Set (Metric.sphere (0 : Space) 1),
      IsOpen U ∧ U.Nonempty ∧ ∀ u ∈ U, 3 ≤ maxCount r (u : Space) := by
  obtain ⟨c₁, a₁, d₁, c₂, a₂, d₂, c₃, a₃, d₃, h₁, h12, h₂, h23, h₃, h31⟩ := h
  let P : Space → Prop := fun u =>
    (height r u c₁ < height r u a₁ ∧ height r u d₁ < height r u a₁) ∧
    (height r u c₂ < height r u a₂ ∧ height r u d₂ < height r u a₂) ∧
    (height r u c₃ < height r u a₃ ∧ height r u d₃ < height r u a₃)
  refine ⟨{u | P u}, ?_, ?_, ?_⟩
  · have hc : ∀ x, Continuous fun u : Metric.sphere (0 : Space) 1 => height r (u : Space) x :=
      fun x => continuous_subtype_val.inner continuous_const
    exact ((isOpen_lt (hc _) (hc _)).and (isOpen_lt (hc _) (hc _))).and
      (((isOpen_lt (hc _) (hc _)).and (isOpen_lt (hc _) (hc _))).and
        ((isOpen_lt (hc _) (hc _)).and (isOpen_lt (hc _) (hc _))))
  · have hn : 0 < ‖v‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hv)
    refine ⟨⟨‖v‖⁻¹ • v, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]⟩, ?_⟩
    simp only [P, mem_ofPred_eq, height_smul]
    exact ⟨⟨mul_lt_mul_of_pos_left h₁.2.2.1 hn, mul_lt_mul_of_pos_left h₁.2.2.2 hn⟩,
      ⟨mul_lt_mul_of_pos_left h₂.2.2.1 hn, mul_lt_mul_of_pos_left h₂.2.2.2 hn⟩,
      ⟨mul_lt_mul_of_pos_left h₃.2.2.1 hn, mul_lt_mul_of_pos_left h₃.2.2.2 hn⟩⟩
  · rintro u ⟨⟨p₁, q₁⟩, ⟨p₂, q₂⟩, ⟨p₃, q₃⟩⟩
    exact HasThreeBumps.three_le_encard (analyticOnNhd_height hr _) (periodic_height hr _)
      ⟨c₁, a₁, d₁, c₂, a₂, d₂, c₃, a₃, d₃, ⟨h₁.1, h₁.2.1, p₁, q₁⟩, h12,
        ⟨h₂.1, h₂.2.1, p₂, q₂⟩, h23, ⟨h₃.1, h₃.2.1, p₃, q₃⟩, h31⟩

/-! ### Calculus facts -/

/-- A smooth knot has derivative `r'(t)` at every `t`. -/
private theorem hasDerivAt_curve (hr : IsSmoothKnot r) (t : ℝ) : HasDerivAt r (deriv r t) t :=
  ((hr.smooth.differentiable (by simp)) t).hasDerivAt

/-- The velocity of a smooth knot has derivative `r''(t)` at every `t`. -/
private theorem hasDerivAt_deriv_curve (hr : IsSmoothKnot r) (t : ℝ) :
    HasDerivAt (deriv r) (deriv (deriv r) t) t :=
  (hr.smooth.analyticOnNhd.deriv t (mem_univ t)).differentiableAt.hasDerivAt

/-- The derivative `⟪v, r'⟫` of a height of a smooth knot has derivative `⟪v, r''(t)⟫`. -/
private theorem hasDerivAt_inner_deriv (hr : IsSmoothKnot r) (v : Space) (t : ℝ) :
    HasDerivAt (fun s => inner ℝ v (deriv r s)) (inner ℝ v (deriv (deriv r) t)) t := by
  have := (hasDerivAt_const t v).inner ℝ (hasDerivAt_deriv_curve hr t)
  simp only [inner_zero_left, add_zero] at this
  exact this

/-- A function with positive derivative at `x` is below `g x` just to the left of `x` and above
`g x` just to the right. -/
private theorem eventually_lt_of_hasDerivAt_pos {g : ℝ → ℝ} {b x : ℝ} (hg : HasDerivAt g b x)
    (hb : 0 < b) : ∀ᶠ y in 𝓝[≠] x, (y < x → g y < g x) ∧ (x < y → g x < g y) := by
  have h := (hasDerivAt_iff_tendsto_slope.1 hg).eventually (eventually_gt_nhds hb)
  filter_upwards [h] with y hy
  rw [slope_def_field] at hy
  constructor
  · intro hyx
    have : y - x < 0 := by linarith
    have := (div_pos_iff.1 hy).resolve_left (fun h => by linarith [h.2])
    linarith [this.1]
  · intro hxy
    have : 0 < y - x := by linarith
    have := (div_pos_iff.1 hy).resolve_right (fun h => by linarith [h.2])
    linarith [this.1]

/-- A function with negative derivative at `x` is above `g x` just to the left of `x` and below
`g x` just to the right. -/
private theorem eventually_lt_of_hasDerivAt_neg {g : ℝ → ℝ} {b x : ℝ} (hg : HasDerivAt g b x)
    (hb : b < 0) : ∀ᶠ y in 𝓝[≠] x, (y < x → g x < g y) ∧ (x < y → g y < g x) := by
  filter_upwards [eventually_lt_of_hasDerivAt_pos hg.neg (neg_pos.2 hb)] with y hy
  exact ⟨fun h => neg_lt_neg_iff.1 (hy.1 h), fun h => neg_lt_neg_iff.1 (hy.2 h)⟩

/-- Second derivative test, strict form: if `f` has derivative `f'` everywhere, `f'(x) = 0` and
`f'` has positive derivative at `x`, then `x` is a strict local minimum of `f`. -/
private theorem eventually_lt_of_deriv2_pos {f f' : ℝ → ℝ} (hf : ∀ z, HasDerivAt f (f' z) z)
    {x b : ℝ}
    (h0 : f' x = 0) (h2 : HasDerivAt f' b x) (hb : 0 < b) : ∀ᶠ y in 𝓝[≠] x, f x < f y := by
  have h := eventually_lt_of_hasDerivAt_pos h2 hb
  rw [h0, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, hε'⟩ := h
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨ε, hε, fun y hy hyx => ?_⟩
  rw [Real.dist_eq] at hy
  have hmem : ∀ z, |z - x| < ε → z ≠ x → z ∈ ({x}ᶜ : Set ℝ) := fun z _ hz => hz
  rcases lt_or_gt_of_ne (show y ≠ x from hyx) with hlt | hgt
  · refine strictAntiOn_of_deriv_neg (convex_Icc y x)
      (fun z _ => (hf z).continuousAt.continuousWithinAt) (fun z hz => ?_)
      (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt
    rw [interior_Icc] at hz
    rw [(hf z).deriv]
    have hzx : |z - x| < ε := by rw [abs_lt] at hy ⊢; constructor <;> linarith [hz.1, hz.2]
    exact (hε' (by rwa [Real.dist_eq]) (hmem z hzx hz.2.ne)).1 hz.2
  · refine strictMonoOn_of_deriv_pos (convex_Icc x y)
      (fun z _ => (hf z).continuousAt.continuousWithinAt) (fun z hz => ?_)
      (left_mem_Icc.2 hgt.le) (right_mem_Icc.2 hgt.le) hgt
    rw [interior_Icc] at hz
    rw [(hf z).deriv]
    have hzx : |z - x| < ε := by rw [abs_lt] at hy ⊢; constructor <;> linarith [hz.1, hz.2]
    exact (hε' (by rwa [Real.dist_eq]) (hmem z hzx hz.1.ne')).2 hz.1

/-! ### Bumps near a point -/

/-- A strict local maximum `a` of `f` is the peak of a bump inside `(a - ε, a + ε)`. -/
private theorem exists_isBump_of_isStrictLocalMaxAt {f : ℝ → ℝ} {a ε : ℝ}
    (h : IsStrictLocalMaxAt f a) (hε : 0 < ε) :
    ∃ c d, a - ε < c ∧ d < a + ε ∧ IsBump f c a d := by
  unfold IsStrictLocalMaxAt at h
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨η, hη, hη'⟩ := h
  set m := min ε η / 2 with hm
  have hm0 : 0 < m := by positivity
  have hmε : m < ε := by have := min_le_left ε η; linarith
  have hmη : m < η := by have := min_le_right ε η; linarith
  refine ⟨a - m, a + m, by linarith, by linarith, by linarith, by linarith, ?_, ?_⟩
  · exact hη' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      (mem_compl_singleton_iff.2 (by linarith : a - m < a).ne)
  · exact hη' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      (mem_compl_singleton_iff.2 (by linarith : a < a + m).ne')

/-- If `g` has nonzero derivative `b` at `x` and `g c₀ < g x` for a point `c₀` within `ε` of `x`
on the side where `g` increases towards `c₀` (to the right of `x` when `b > 0`, to the left when
`b < 0`), then `x` is the peak of a bump of `g` inside `(x - ε, x + ε)`. -/
private theorem exists_isBump_of_hasDerivAt {g : ℝ → ℝ} {b x c₀ ε : ℝ} (hg : HasDerivAt g b x)
    (hb : b ≠ 0) (hc₀ : g c₀ < g x) (hsign : 0 < b ↔ x < c₀) (hcε : |c₀ - x| < ε) :
    ∃ c d, x - ε < c ∧ d < x + ε ∧ IsBump g c x d := by
  have hε : 0 < ε := lt_of_le_of_lt (abs_nonneg _) hcε
  have hc₀x : c₀ ≠ x := by rintro rfl; exact lt_irrefl _ hc₀
  rcases lt_or_gt_of_ne hb with hneg | hpos
  · -- `g` decreases at `x`; `c₀` is to the left
    have hc : c₀ < x := lt_of_le_of_ne (not_lt.1 fun h => absurd (hsign.2 h) (by linarith)) hc₀x
    have h := eventually_lt_of_hasDerivAt_neg hg hneg
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
    obtain ⟨η, hη, hη'⟩ := h
    set m := min ε η / 2 with hm
    have hm0 : 0 < m := by positivity
    have hmε : m < ε := by have := min_le_left ε η; linarith
    have hmη : m < η := by have := min_le_right ε η; linarith
    refine ⟨c₀, x + m, ?_, by linarith, hc, by linarith, hc₀, ?_⟩
    · rw [abs_lt] at hcε; linarith
    · exact (hη' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
        (mem_compl_singleton_iff.2 (by linarith : x < x + m).ne')).2 (by linarith)
  · -- `g` increases at `x`; `c₀` is to the right
    have hc : x < c₀ := hsign.1 hpos
    have h := eventually_lt_of_hasDerivAt_pos hg hpos
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
    obtain ⟨η, hη, hη'⟩ := h
    set m := min ε η / 2 with hm
    have hm0 : 0 < m := by positivity
    have hmε : m < ε := by have := min_le_left ε η; linarith
    have hmη : m < η := by have := min_le_right ε η; linarith
    refine ⟨x - m, c₀, by linarith, ?_, by linarith, hc, ?_, hc₀⟩
    · rw [abs_lt] at hcε; linarith
    · exact (hη' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
        (mem_compl_singleton_iff.2 (by linarith : x - m < x).ne)).1 (by linarith)

/-! ### Persistence under tilting -/

/-- A strict inequality between two values of the height in the direction `v` persists for the
heights in the directions `v + δ w` with `δ` near `0`. -/
private theorem eventually_height_lt {v w : Space} {p q : ℝ} (h : height r v p < height r v q) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), height r (v + δ • w) p < height r (v + δ • w) q := by
  simp only [height_add, height_smul]
  refine Tendsto.eventually_lt ?_ ?_ (by simpa using h) <;>
    exact ((continuous_const.add (continuous_id.mul continuous_const)).tendsto' _ _ (by simp))

/-- A bump of the height in the direction `v` persists for the heights in the directions
`v + δ w` with `δ` near `0`. -/
private theorem IsBump.eventually_tilt {v w : Space} {c a d : ℝ} (h : IsBump (height r v) c a d) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), IsBump (height r (v + δ • w)) c a d := by
  filter_upwards [eventually_height_lt (w := w) h.2.2.1, eventually_height_lt (w := w) h.2.2.2]
    with δ h1 h2
  exact ⟨h.1, h.2.1, h1, h2⟩

/-- A property that holds for all `δ` near `0` holds for some `δ > 0`. -/
private theorem exists_pos_of_eventually {p : ℝ → Prop} (h : ∀ᶠ δ in 𝓝 (0 : ℝ), p δ) :
    ∃ δ, 0 < δ ∧ p δ := by
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨ε / 2, by positivity, hε' ?_⟩
  rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith

/-- The direction `v + δ w` is nonzero for `δ` near `0` when `v ≠ 0`. -/
private theorem eventually_ne_zero_tilt {v : Space} (hv : v ≠ 0) (w : Space) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), v + δ • w ≠ 0 :=
  (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually_ne
    (by simpa using hv)

/-! ### Two maxima of a height -/

/-- If a real function `f` has at least two strict local maxima in `[0, 2π)`, then it has strict
local maxima at two distinct points `x ≠ y` of `[0, 2π)`. -/
private theorem exists_two_of_two_le {f : ℝ → ℝ}
    (h : 2 ≤ {t ∈ Ico (0 : ℝ) period | IsStrictLocalMaxAt f t}.encard) :
    ∃ x y, x ∈ Ico (0 : ℝ) period ∧ y ∈ Ico (0 : ℝ) period ∧ x ≠ y ∧
      IsStrictLocalMaxAt f x ∧ IsStrictLocalMaxAt f y := by
  obtain ⟨x, y, hx, hy, hxy⟩ := one_lt_encard_iff.1 (lt_of_lt_of_le (by norm_num) h)
  exact ⟨x, y, hx.1, hy.1, hxy, hx.2, hy.2⟩

/-- A strict local maximum `x` of a `2π`-periodic function, not congruent to `t₀` modulo `2π`,
has a representative in `(t₀, t₀ + 2π)` that is again a strict local maximum. -/
private theorem exists_rep_of_isStrictLocalMaxAt {f : ℝ → ℝ} (hper : Function.Periodic f period)
    {t₀ x : ℝ} (hx : IsStrictLocalMaxAt f x) (hne : ∀ n : ℤ, x ≠ t₀ + n * period) :
    ∃ a ∈ Ioo t₀ (t₀ + period), IsStrictLocalMaxAt f a ∧ ∃ n : ℤ, a = x - n * period := by
  have hp := period_pos
  have hmem := toIocMod_mem_Ioc hp t₀ x
  refine ⟨toIocMod hp t₀ x, ⟨hmem.1, lt_of_le_of_ne hmem.2 fun he => ?_⟩, ?_,
    toIocDiv hp t₀ x, ?_⟩
  · apply hne (toIocDiv hp t₀ x + 1)
    have := self_sub_toIocDiv_zsmul hp t₀ x
    rw [zsmul_eq_mul] at this
    push_cast
    linarith
  · rw [← self_sub_toIocDiv_zsmul, sub_eq_add_neg]
    exact IsStrictLocalMaxAt.add_of_forall (fun y => by rw [← sub_eq_add_neg, hper.sub_zsmul_eq])
      hx
  · rw [← self_sub_toIocDiv_zsmul, zsmul_eq_mul]

/-! ### Birth -/

/-- Birth of a bump, the ordered case: `t₀ < a₁ < a₂ < t₀ + 2π`. -/
private theorem hasThreeBumps_of_birth_ordered (hr : IsSmoothKnot r) {v₀ : Space} (hv₀ : v₀ ≠ 0)
    {t₀ a₁ a₂ : ℝ} (hcrit : inner ℝ v₀ (deriv r t₀) = 0)
    (hlow : ∃ᶠ c in 𝓝 t₀, height r v₀ c < height r v₀ t₀)
    (h₁ : IsStrictLocalMaxAt (height r v₀) a₁) (h₂ : IsStrictLocalMaxAt (height r v₀) a₂)
    (ht₁ : t₀ < a₁) (h12 : a₁ < a₂) (h₂t : a₂ < t₀ + period) :
    ∃ v : Space, v ≠ 0 ∧ HasThreeBumps (height r v) := by
  set ε := min (min ((a₁ - t₀) / 2) ((a₂ - a₁) / 2)) ((t₀ + period - a₂) / 2) with hε
  have hε1 : ε ≤ (a₁ - t₀) / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ (a₂ - a₁) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ (t₀ + period - a₂) / 2 := min_le_right _ _
  have hε0 : 0 < ε := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
  obtain ⟨c₁, d₁, hc₁, hd₁, hb₁⟩ := exists_isBump_of_isStrictLocalMaxAt h₁ hε0
  obtain ⟨c₂, d₂, hc₂, hd₂, hb₂⟩ := exists_isBump_of_isStrictLocalMaxAt h₂ hε0
  obtain ⟨c₀, hc₀, hc₀ε⟩ := (hlow.and_eventually (Metric.ball_mem_nhds t₀ hε0)).exists
  rw [Real.dist_eq] at hc₀ε
  have hc₀t : c₀ ≠ t₀ := by rintro rfl; exact lt_irrefl _ hc₀
  set σ : ℝ := if t₀ < c₀ then 1 else -1 with hσ
  set w : Space := σ • deriv r t₀ with hw
  have hr' : 0 < ‖deriv r t₀‖ ^ 2 := by
    have := hr.regular t₀; unfold velocity at this; positivity
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), (IsBump (height r (v₀ + δ • w)) c₁ a₁ d₁ ∧
      IsBump (height r (v₀ + δ • w)) c₂ a₂ d₂) ∧
      height r (v₀ + δ • w) c₀ < height r (v₀ + δ • w) t₀ ∧ v₀ + δ • w ≠ 0 :=
    (hb₁.eventually_tilt.and hb₂.eventually_tilt).and
      ((eventually_height_lt hc₀).and (eventually_ne_zero_tilt hv₀ w))
  obtain ⟨δ, hδ0, ⟨hB₁, hB₂⟩, hδc₀, hδne⟩ :=
    exists_pos_of_eventually hev
  have hder : HasDerivAt (height r (v₀ + δ • w)) (δ * σ * ‖deriv r t₀‖ ^ 2) t₀ := by
    convert hasDerivAt_height hr (v₀ + δ • w) t₀ using 1
    rw [inner_add_left, hcrit, hw, inner_smul_left, inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [RCLike.conj_to_real]
    ring
  have hσ' : σ = 1 ∨ σ = -1 := by rw [hσ]; split_ifs <;> simp
  have hb : δ * σ * ‖deriv r t₀‖ ^ 2 ≠ 0 := by
    rcases hσ' with h | h <;> rw [h] <;> nlinarith
  have hsign : 0 < δ * σ * ‖deriv r t₀‖ ^ 2 ↔ t₀ < c₀ := by
    rw [hσ]
    split_ifs with h
    · simp only [h, iff_true]; positivity
    · simp only [h, iff_false, not_lt]; nlinarith
  obtain ⟨c, d, hc, hd, hb₀⟩ := exists_isBump_of_hasDerivAt hder hb hδc₀ hsign hc₀ε
  exact ⟨v₀ + δ • w, hδne, c, t₀, d, c₁, a₁, d₁, c₂, a₂, d₂, hb₀, by linarith, hB₁, by linarith,
    hB₂, by linarith⟩

/-- **Birth of a bump.** Let `r` be a smooth knot such that every unit direction with a
nonconstant height has at least two strict local maxima of the height in `[0, 2π)`. If `t₀` is a
critical point of the height in a unit direction `v₀` that is not a strict local maximum and not
a local minimum, then the height in some nonzero direction has three bumps in a period. -/
private theorem hasThreeBumps_of_birth (hr : IsSmoothKnot r)
    (h2 : ∀ v : Space, ‖v‖ = 1 → (∃ t, height r v t ≠ height r v 0) → 2 ≤ maxCount r v)
    {v₀ : Space} (hv₀ : ‖v₀‖ = 1) {t₀ : ℝ} (hcrit : inner ℝ v₀ (deriv r t₀) = 0)
    (hnmax : ¬ IsStrictLocalMaxAt (height r v₀) t₀)
    (hlow : ∃ᶠ c in 𝓝 t₀, height r v₀ c < height r v₀ t₀) :
    ∃ v : Space, v ≠ 0 ∧ HasThreeBumps (height r v) := by
  have hv₀' : v₀ ≠ 0 := by rintro rfl; simp at hv₀
  have hnc : ∃ t, height r v₀ t ≠ height r v₀ 0 := by
    obtain ⟨c, hc⟩ := hlow.exists
    by_contra h
    push Not at h
    rw [h c, h t₀] at hc
    exact lt_irrefl _ hc
  obtain ⟨x, y, hx, hy, hxy, mx, my⟩ := exists_two_of_two_le (h2 v₀ hv₀ hnc)
  have hper := periodic_height hr v₀
  have hne : ∀ z, IsStrictLocalMaxAt (height r v₀) z → ∀ n : ℤ, z ≠ t₀ + n * period := by
    rintro z hz n rfl
    apply hnmax
    have := IsStrictLocalMaxAt.add_of_forall (c := -(n * period))
      (fun s => by rw [← sub_eq_add_neg, ← zsmul_eq_mul, hper.sub_zsmul_eq]) hz
    simpa using this
  obtain ⟨a, ha, ma, n, rfl⟩ := exists_rep_of_isStrictLocalMaxAt hper mx (hne x mx)
  obtain ⟨b, hb, mb, m, rfl⟩ := exists_rep_of_isStrictLocalMaxAt hper my (hne y my)
  rcases lt_trichotomy (x - n * period) (y - m * period) with hlt | heq | hgt
  · exact hasThreeBumps_of_birth_ordered hr hv₀' hcrit hlow ma mb ha.1 hlt hb.2
  · exact absurd (eq_of_mem_Ico_of_eq_add hy hx (n - m) (by push_cast; linarith)) hxy
  · exact hasThreeBumps_of_birth_ordered hr hv₀' hcrit hlow mb ma hb.1 hgt ha.2

/-! ### Split -/

/-- **Splitting a degenerate maximum.** Let `r` be a smooth knot such that every unit direction
with a nonconstant height has at least two strict local maxima of the height in `[0, 2π)`. If
`t₀` is a strict local maximum of the height in a unit direction `v₀` with
`⟪v₀, r'(t₀)⟫ = ⟪v₀, r''(t₀)⟫ = 0`, and `w` satisfies `⟪w, r'(t₀)⟫ = 0 < ⟪w, r''(t₀)⟫`, then the
height in some nonzero direction has three bumps in a period. -/
private theorem hasThreeBumps_of_split (hr : IsSmoothKnot r)
    (h2 : ∀ v : Space, ‖v‖ = 1 → (∃ t, height r v t ≠ height r v 0) → 2 ≤ maxCount r v)
    {v₀ : Space} (hv₀ : ‖v₀‖ = 1) {t₀ : ℝ} (hmax : IsStrictLocalMaxAt (height r v₀) t₀)
    (hd1 : inner ℝ v₀ (deriv r t₀) = 0) (hd2 : inner ℝ v₀ (deriv (deriv r) t₀) = 0)
    {w : Space} (hw1 : inner ℝ w (deriv r t₀) = 0) (hw2 : 0 < inner ℝ w (deriv (deriv r) t₀)) :
    ∃ v : Space, v ≠ 0 ∧ HasThreeBumps (height r v) := by
  have hv₀' : v₀ ≠ 0 := by rintro rfl; simp at hv₀
  have hper := periodic_height hr v₀
  have hnc : ∃ t, height r v₀ t ≠ height r v₀ 0 := by
    obtain ⟨c, hc⟩ := hmax.exists
    by_contra h
    push Not at h
    rw [h c, h t₀] at hc
    exact lt_irrefl _ hc
  obtain ⟨x, y, hx, hy, hxy, mx, my⟩ := exists_two_of_two_le (h2 v₀ hv₀ hnc)
  -- one of the two maxima is not congruent to `t₀`
  have hpick : ∃ z, IsStrictLocalMaxAt (height r v₀) z ∧ ∀ n : ℤ, z ≠ t₀ + n * period := by
    by_contra hcon
    push Not at hcon
    obtain ⟨n, hn⟩ := hcon x mx
    obtain ⟨m, hm⟩ := hcon y my
    exact hxy (eq_of_mem_Ico_of_eq_add hy hx (n - m) (by push_cast; linarith))
  obtain ⟨z, mz, hz⟩ := hpick
  obtain ⟨a, ha, ma, -⟩ := exists_rep_of_isStrictLocalMaxAt hper mz hz
  set ε := min ((a - t₀) / 2) ((t₀ + period - a) / 2) with hε
  have hε1 : ε ≤ (a - t₀) / 2 := min_le_left _ _
  have hε2 : ε ≤ (t₀ + period - a) / 2 := min_le_right _ _
  have hε0 : 0 < ε := lt_min (by linarith [ha.1]) (by linarith [ha.2])
  obtain ⟨c₂, d₂, hc₂, hd₂, hb₂⟩ := exists_isBump_of_isStrictLocalMaxAt ma hε0
  obtain ⟨c, d, hc, hd, hb₀⟩ := exists_isBump_of_isStrictLocalMaxAt hmax hε0
  have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), (IsBump (height r (v₀ + δ • w)) c₂ a d₂ ∧
      IsBump (height r (v₀ + δ • w)) c t₀ d) ∧ v₀ + δ • w ≠ 0 :=
    (hb₂.eventually_tilt.and hb₀.eventually_tilt).and (eventually_ne_zero_tilt hv₀' w)
  obtain ⟨δ, hδ0, ⟨hB₂, hB₀⟩, hδne⟩ :=
    exists_pos_of_eventually hev
  set v := v₀ + δ • w with hv
  have hmin : ∀ᶠ s in 𝓝[≠] t₀, height r v t₀ < height r v s := by
    refine eventually_lt_of_deriv2_pos (f' := fun s => inner ℝ v (deriv r s))
      (hasDerivAt_height hr v) ?_ (hasDerivAt_inner_deriv hr v t₀) ?_
    · simp only [hv, inner_add_left, inner_smul_left, hd1, hw1, RCLike.conj_to_real]; ring
    · simp only [hv, inner_add_left, inner_smul_left, hd2, RCLike.conj_to_real, zero_add]
      positivity
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmin
  obtain ⟨η, hη, hη'⟩ := hmin
  obtain ⟨hct, htd, hB₀c, hB₀d⟩ := hB₀
  set m := min (min (t₀ - c) (d - t₀)) η / 2 with hm
  have e1 := min_le_left (min (t₀ - c) (d - t₀)) η
  have e2 := min_le_right (min (t₀ - c) (d - t₀)) η
  have e3 := min_le_left (t₀ - c) (d - t₀)
  have e4 := min_le_right (t₀ - c) (d - t₀)
  have hm0 : 0 < m := by
    have : 0 < min (min (t₀ - c) (d - t₀)) η := lt_min (lt_min (by linarith) (by linarith)) hη
    positivity
  have hm1 : m < t₀ - c := by linarith
  have hm2 : m < d - t₀ := by linarith
  have hm3 : m < η := by linarith
  have hs₁ : height r v t₀ < height r v (t₀ - m) :=
    hη' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      (mem_compl_singleton_iff.2 (by linarith : t₀ - m < t₀).ne)
  have hs₂ : height r v t₀ < height r v (t₀ + m) :=
    hη' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      (mem_compl_singleton_iff.2 (by linarith : t₀ < t₀ + m).ne')
  exact ⟨v, hδne, c, t₀ - m, t₀, t₀, t₀ + m, d, c₂, a, d₂,
    ⟨by linarith, by linarith, hB₀c.trans hs₁, hs₁⟩, le_rfl,
    ⟨by linarith, by linarith, hs₂, hB₀d.trans hs₂⟩, by linarith, hB₂, by linarith⟩

/-! ### The planar case -/

/-- A strict local maximum is a local maximum. -/
private theorem isLocalMax_of_isStrictLocalMaxAt {f : ℝ → ℝ} {t : ℝ} (h : IsStrictLocalMaxAt f t) :
    IsLocalMax f t := by
  unfold IsStrictLocalMaxAt at h
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with s hs
  by_cases hst : s = t
  · rw [hst]
  · exact (hs hst).le

/-- If the height of a smooth knot in the direction `v` is constant, then `⟪v, r'⟫` vanishes. -/
private theorem inner_deriv_eq_zero_of_const (hr : IsSmoothKnot r) {v : Space} {t₀ : ℝ}
    (h : ∀ t, height r v t = height r v t₀) (t : ℝ) : inner ℝ v (deriv r t) = 0 := by
  have h1 := hasDerivAt_height hr v t
  rw [show height r v = fun _ => height r v t₀ from funext h] at h1
  exact h1.unique (hasDerivAt_const t _)

/-- A smooth knot has no direction `e` with `⟪e, r'(t)⟫ ≠ 0` for every `t`: the height in such a
direction would be strictly monotone, contradicting periodicity. -/
private theorem false_of_inner_deriv_ne_zero (hr : IsSmoothKnot r) {e : Space}
    (he : ∀ t, inner ℝ e (deriv r t) ≠ 0) : False := by
  have hcont : Continuous fun t => inner ℝ e (deriv r t) :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_inner_deriv hr e t).continuousAt
  have hsign : (∀ t, 0 < inner ℝ e (deriv r t)) ∨ (∀ t, inner ℝ e (deriv r t) < 0) := by
    rcases lt_or_gt_of_ne (he 0) with h0 | h0
    · right; intro t; by_contra h; push Not at h
      obtain ⟨c, hc⟩ := intermediate_value_univ 0 t hcont ⟨h0.le, h⟩
      exact he c hc
    · left; intro t; by_contra h; push Not at h
      obtain ⟨c, hc⟩ := intermediate_value_univ t 0 hcont ⟨h, h0.le⟩
      exact he c hc
  have hp := periodic_height hr e 0
  rw [zero_add] at hp
  rcases hsign with h | h
  · have := strictMonoOn_of_deriv_pos (convex_Icc 0 period)
      (fun z _ => (hasDerivAt_height hr e z).continuousAt.continuousWithinAt)
      (fun z _ => by rw [(hasDerivAt_height hr e z).deriv]; exact h z)
      (left_mem_Icc.2 period_pos.le) (right_mem_Icc.2 period_pos.le) period_pos
    linarith
  · have := strictAntiOn_of_deriv_neg (convex_Icc 0 period)
      (fun z _ => (hasDerivAt_height hr e z).continuousAt.continuousWithinAt)
      (fun z _ => by rw [(hasDerivAt_height hr e z).deriv]; exact h z)
      (left_mem_Icc.2 period_pos.le) (right_mem_Icc.2 period_pos.le) period_pos
    linarith

/-- **Birth at an antitone critical point.** Under the two-maxima hypothesis, if the derivative
`⟪v₀, r'⟫` of the height in a unit direction `v₀` vanishes at `t₀` and is nonpositive on
`(t₀ - η, t₀ + η)`, and the height is not constant, then the height in some nonzero direction has
three bumps in a period. -/
private theorem hasThreeBumps_of_antitone (hr : IsSmoothKnot r)
    (h2 : ∀ v : Space, ‖v‖ = 1 → (∃ t, height r v t ≠ height r v 0) → 2 ≤ maxCount r v)
    {v₀ : Space} (hv₀ : ‖v₀‖ = 1) {t₀ η : ℝ} (hη : 0 < η)
    (hcrit : inner ℝ v₀ (deriv r t₀) = 0)
    (hnonpos : ∀ t, |t - t₀| < η → inner ℝ v₀ (deriv r t) ≤ 0)
    (hnc : ¬ ∀ t, height r v₀ t = height r v₀ t₀) :
    ∃ v : Space, v ≠ 0 ∧ HasThreeBumps (height r v) := by
  have hanti : ∀ x y, |x - t₀| < η → |y - t₀| < η → x < y →
      height r v₀ y ≤ height r v₀ x := by
    intro x y hx hy hxy
    refine antitoneOn_of_deriv_nonpos (convex_Icc x y)
      (fun z _ => (hasDerivAt_height hr v₀ z).continuousAt.continuousWithinAt)
      (fun z _ => (hasDerivAt_height hr v₀ z).differentiableAt.differentiableWithinAt)
      (fun z hz => ?_) (left_mem_Icc.2 hxy.le) (right_mem_Icc.2 hxy.le) hxy.le
    rw [interior_Icc] at hz
    rw [(hasDerivAt_height hr v₀ z).deriv]
    refine hnonpos z ?_
    rw [abs_lt] at hx hy ⊢; constructor <;> linarith [hz.1, hz.2]
  refine hasThreeBumps_of_birth hr h2 hv₀ hcrit ?_ ?_
  · intro hmax
    unfold IsStrictLocalMaxAt at hmax
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmax
    obtain ⟨ε, hε, hε'⟩ := hmax
    set m := min ε η / 2 with hm
    have e1 := min_le_left ε η
    have e2 := min_le_right ε η
    have hm0 : 0 < m := by positivity
    have h1 := hε' (y := t₀ - m) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      (mem_compl_singleton_iff.2 (by linarith : t₀ - m < t₀).ne)
    have h2' := hanti (t₀ - m) t₀ (by rw [abs_lt]; constructor <;> linarith)
      (by simpa using hη) (by linarith)
    linarith
  · by_contra hfr
    rw [not_frequently] at hfr
    apply hnc
    refine eq_of_frequently_eq (analyticOnNhd_height hr v₀) ?_
    have hev : ∀ᶠ s in 𝓝[>] t₀, height r v₀ s = height r v₀ t₀ := by
      filter_upwards [nhdsWithin_le_nhds hfr, Ioo_mem_nhdsGT (by linarith : t₀ < t₀ + η)]
        with s hs1 hs2
      refine le_antisymm (hanti t₀ s (by simpa using hη) ?_ hs2.1) (not_lt.1 hs1)
      rw [abs_lt]; constructor <;> linarith [hs2.1, hs2.2]
    exact hev.frequently.filter_mono (nhdsGT_le_nhdsNE t₀)

/-- A continuous real function without local extrema is strictly monotone or strictly
antitone. -/
private theorem strictMono_or_strictAnti_of_forall_not {α : ℝ → ℝ} (hα : Continuous α)
    (h : ∀ t, ¬ IsLocalMax α t ∧ ¬ IsLocalMin α t) : StrictMono α ∨ StrictAnti α := by
  have key : ∀ a b, a < b → α a ≠ α b := by
    intro a b hab heq
    obtain ⟨p, hp, hpmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le) hα.continuousOn
    obtain ⟨q, hq, hqmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab.le) hα.continuousOn
    have hend : ∀ x ∈ Icc a b, x ∉ Ioo a b → α x = α a := by
      intro x hx hxn
      rcases eq_or_lt_of_le hx.1 with h1 | h1
      · rw [h1]
      rcases eq_or_lt_of_le hx.2 with h2 | h2
      · rw [h2, heq]
      · exact absurd ⟨h1, h2⟩ hxn
    by_cases hpi : p ∈ Ioo a b
    · exact (h p).1 (hpmax.isLocalMax (Icc_mem_nhds hpi.1 hpi.2))
    by_cases hqi : q ∈ Ioo a b
    · exact (h q).2 (hqmin.isLocalMin (Icc_mem_nhds hqi.1 hqi.2))
    have hpa := hend p hp hpi
    have hqa := hend q hq hqi
    set m := (a + b) / 2
    have hm : m ∈ Ioo a b := ⟨by simp only [m]; linarith, by simp only [m]; linarith⟩
    have h1 : α m ≤ α p := hpmax (Ioo_subset_Icc_self hm)
    have h2 : α q ≤ α m := hqmin (Ioo_subset_Icc_self hm)
    have hmmax : IsMaxOn α (Icc a b) m := fun x hx => by
      have : α x ≤ α p := hpmax hx
      change α x ≤ α m
      linarith
    exact (h m).1 (hmmax.isLocalMax (Icc_mem_nhds hm.1 hm.2))
  refine hα.strictMono_of_inj fun a b hab => ?_
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact key a b hlt hab
  · exact key b a hgt hab.symm

/-- The norm of `a e₁ + b e₂` for orthonormal `e₁, e₂` and `a² + b² = 1` is `1`. -/
private theorem norm_smul_add_smul_eq_one {e₁ e₂ : Space} (h₁ : ‖e₁‖ = 1) (h₂ : ‖e₂‖ = 1)
    (h₁₂ : inner ℝ e₁ e₂ = 0) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) : ‖a • e₁ + b • e₂‖ = 1 := by
  have hsq : ‖a • e₁ + b • e₂‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, h₁₂,
      h₁, h₂, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [sq_abs a, sq_abs b]
  have := norm_nonneg (a • e₁ + b • e₂)
  nlinarith

/-- **Planar case.** Let `r` be a smooth knot such that every unit direction with a nonconstant
height has at least two strict local maxima of the height in `[0, 2π)`. If the height in a unit
direction `B` is constant, then the height in some nonzero direction has three bumps in a
period. -/
private theorem hasThreeBumps_of_planar (hr : IsSmoothKnot r)
    (h2 : ∀ v : Space, ‖v‖ = 1 → (∃ t, height r v t ≠ height r v 0) → 2 ≤ maxCount r v)
    {B : Space} (hB : ‖B‖ = 1) (hconst : ∀ t, height r B t = height r B 0) :
    ∃ v : Space, v ≠ 0 ∧ HasThreeBumps (height r v) := by
  classical
  have hBr' := inner_deriv_eq_zero_of_const hr hconst
  -- an orthonormal frame `B, e₁, e₂`
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (E := Space) (ι := Fin 3) (by simp) (v := fun _ => B) (s := {0}) (by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [mem_singleton_iff] at hi hj
      subst hi hj
      simp [hB])
  have hb0 : b 0 = B := hb 0 rfl
  set e₁ := b 1 with he₁
  set e₂ := b 2 with he₂
  have hdec : ∀ y : Space, y = inner ℝ B y • B + inner ℝ e₁ y • e₁ + inner ℝ e₂ y • e₂ := by
    intro y
    conv_lhs => rw [← b.sum_repr' y]
    rw [Fin.sum_univ_three, hb0]
  have hn₁ : ‖e₁‖ = 1 := b.orthonormal.1 1
  have hn₂ : ‖e₂‖ = 1 := b.orthonormal.1 2
  have h₁₂ : inner ℝ e₁ e₂ = 0 := b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)
  -- the curve in the plane, as a complex curve
  set z : ℝ → ℂ := fun t => ((height r e₁ t : ℝ) : ℂ) + ((height r e₂ t : ℝ) : ℂ) * Complex.I
    with hz
  have hzd : ∀ t, HasDerivAt z (((inner ℝ e₁ (deriv r t) : ℝ) : ℂ) +
      ((inner ℝ e₂ (deriv r t) : ℝ) : ℂ) * Complex.I) t := fun t =>
    (hasDerivAt_height hr e₁ t).ofReal_comp.add
      ((hasDerivAt_height hr e₂ t).ofReal_comp.mul_const Complex.I)
  have hderiv : ∀ t, deriv z t = ((inner ℝ e₁ (deriv r t) : ℝ) : ℂ) +
      ((inner ℝ e₂ (deriv r t) : ℝ) : ℂ) * Complex.I := fun t => (hzd t).deriv
  have hre : ∀ t, (deriv z t).re = inner ℝ e₁ (deriv r t) := fun t => by simp [hderiv]
  have him : ∀ t, (deriv z t).im = inner ℝ e₂ (deriv r t) := fun t => by simp [hderiv]
  have hzdiff : Differentiable ℝ z := fun t => (hzd t).differentiableAt
  have hzcont : Continuous (deriv z) := by
    rw [show deriv z = _ from funext hderiv]
    have c1 : Continuous fun t => inner ℝ e₁ (deriv r t) :=
      continuous_iff_continuousAt.2 fun t => (hasDerivAt_inner_deriv hr e₁ t).continuousAt
    have c2 : Continuous fun t => inner ℝ e₂ (deriv r t) :=
      continuous_iff_continuousAt.2 fun t => (hasDerivAt_inner_deriv hr e₂ t).continuousAt
    fun_prop
  have hzne : ∀ t, deriv z t ≠ 0 := by
    intro t h0
    have h1 : inner ℝ e₁ (deriv r t) = 0 := by rw [← hre, h0, Complex.zero_re]
    have h2' : inner ℝ e₂ (deriv r t) = 0 := by rw [← him, h0, Complex.zero_im]
    apply hr.regular t
    unfold velocity
    rw [hdec (deriv r t), hBr' t, h1, h2']
    simp
  have hzper : Function.Periodic z period := fun t => by
    simp only [hz, periodic_height hr e₁ t, periodic_height hr e₂ t]
  have hzinj : InjOn z (Ico 0 period) := by
    intro s hs t ht hst
    have h1 := congrArg Complex.re hst
    have h2' := congrArg Complex.im hst
    simp only [hz, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im] at h1 h2'
    refine hr.injective_on_period hs ht ?_
    rw [hdec (r s), hdec (r t)]
    have hBs : inner ℝ B (r s) = inner ℝ B (r t) := (hconst s).trans (hconst t).symm
    simp only [height] at h1 h2'
    rw [hBs, show inner ℝ e₁ (r s) = inner ℝ e₁ (r t) by linarith,
      show inner ℝ e₂ (r s) = inner ℝ e₂ (r t) by linarith]
  -- a continuous angle of the velocity
  set e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm with he
  have he_apply : ∀ w : EuclideanSpace ℝ (Fin 2), e w = (w 0 : ℂ) + (w 1 : ℂ) * Complex.I :=
    fun w => Complex.orthonormalBasisOneI_repr_symm_apply w
  have hγv : ∀ t, deriv (fun s => e.symm (z s)) t = e.symm (deriv z t) := fun t =>
    (e.symm.hasFDerivAt.comp_hasDerivAt t (hzd t).differentiableAt.hasDerivAt).deriv
  obtain ⟨α, hα, hαv⟩ :=
    PlaneCurve.exists_isContinuousTangentAngle (γ := fun s => e.symm (z s))
    (by
      change Continuous (deriv fun s => e.symm (z s))
      rw [funext hγv]
      exact e.symm.continuous.comp hzcont)
    (fun t => by
      change deriv (fun s => e.symm (z s)) t ≠ 0
      rw [hγv]
      exact (map_ne_zero_iff e.symm e.symm.injective).2 (hzne t))
  have hαz : ∀ t, deriv z t = ((‖deriv z t‖ : ℝ) : ℂ) * Complex.exp (α t * Complex.I) := by
    intro t
    have h1 := congrArg e (hαv t)
    change e (deriv (fun s => e.symm (z s)) t) =
      e (‖deriv (fun s => e.symm (z s)) t‖ • !₂[Real.cos (α t), Real.sin (α t)]) at h1
    rw [hγv, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map, map_smul,
      he_apply] at h1
    rw [h1, Complex.exp_mul_I]
    simp only [Complex.real_smul]
    simp
  set N : ℝ → ℝ := fun t => ‖deriv z t‖ with hN
  have hN0 : ∀ t, 0 < N t := fun t => norm_pos_iff.2 (hzne t)
  have hcos : ∀ t, inner ℝ e₁ (deriv r t) = N t * Real.cos (α t) := fun t => by
    rw [← hre, hαz t, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hsin : ∀ t, inner ℝ e₂ (deriv r t) = N t * Real.sin (α t) := fun t => by
    rw [← him, hαz t, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hrot := RotationIndex.angle_add_period_sub
    ⟨period_pos, hzdiff, hzcont, hzper, hzinj, hα, hzne, hαz⟩
  -- the inner product with a unit vector of the plane
  have hinner : ∀ a c : ℝ, ∀ t, inner ℝ (a • e₁ + c • e₂) (deriv r t) =
      N t * (a * Real.cos (α t) + c * Real.sin (α t)) := fun a c t => by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hcos, hsin]; ring
  by_cases hext : ∃ t₀, IsLocalMax α t₀ ∨ IsLocalMin α t₀
  · obtain ⟨t₀, hloc⟩ := hext
    set s : ℝ := if IsLocalMax α t₀ then 1 else -1 with hs
    set v₀ : Space := (-(s * Real.sin (α t₀))) • e₁ + (s * Real.cos (α t₀)) • e₂ with hv₀
    have hs2 : s ^ 2 = 1 := by rw [hs]; split_ifs <;> norm_num
    have hv₀n : ‖v₀‖ = 1 := norm_smul_add_smul_eq_one hn₁ hn₂ h₁₂ (by
      nlinarith [Real.sin_sq_add_cos_sq (α t₀)])
    have hv₀r : ∀ t, inner ℝ v₀ (deriv r t) = s * N t * Real.sin (α t - (α t₀)) := fun t => by
      rw [hv₀, hinner, Real.sin_sub]; ring
    -- near `t₀`, `s sin (α - (α t₀)) ≤ 0`
    have hnear : ∀ᶠ t in 𝓝 t₀, s * Real.sin (α t - (α t₀)) ≤ 0 := by
      have hc : ∀ᶠ t in 𝓝 t₀, dist (α t) (α t₀) < π :=
        (hα.tendsto t₀).eventually (Metric.ball_mem_nhds _ Real.pi_pos)
      by_cases hmax : IsLocalMax α t₀
      · filter_upwards [hc, hmax] with t ht hmt
        rw [Real.dist_eq, abs_lt] at ht
        simp only [hs, hmax, ite_true, one_mul]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
      · have hmin : IsLocalMin α t₀ := hloc.resolve_left hmax
        filter_upwards [hc, hmin] with t ht hmt
        rw [Real.dist_eq, abs_lt] at ht
        simp only [hs, hmax, ite_false, neg_one_mul, neg_nonpos]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1 hnear
    refine hasThreeBumps_of_antitone hr h2 hv₀n (t₀ := t₀) hη (by rw [hv₀r]; simp)
      (fun t ht => ?_) ?_
    · rw [hv₀r]
      have := hη' (y := t) (by rwa [Real.dist_eq])
      have := (hN0 t).le
      nlinarith
    · intro hc
      have h0 := inner_deriv_eq_zero_of_const hr hc
      apply false_of_inner_deriv_ne_zero hr (e := Real.cos (α t₀) • e₁ + Real.sin (α t₀) • e₂)
      intro t ht
      rw [hinner] at ht
      have hsn : Real.sin (α t - (α t₀)) = 0 := by
        have := h0 t
        rw [hv₀r] at this
        have hs0 : s ≠ 0 := by intro h; rw [h] at hs2; norm_num at hs2
        exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hs0 (hN0 t).ne')
      have hcs : Real.cos (α t₀) * Real.cos (α t) + Real.sin (α t₀) * Real.sin (α t) =
          Real.cos (α t - (α t₀)) := by rw [Real.cos_sub]; ring
      rw [hcs] at ht
      have := Real.sin_sq_add_cos_sq (α t - (α t₀))
      rcases mul_eq_zero.1 ht with h | h
      · exact (hN0 t).ne' h
      · rw [hsn, h] at this; norm_num at this
  · push Not at hext
    exfalso
    have hmono := strictMono_or_strictAnti_of_forall_not hα fun t => hext t
    -- the height in the direction `e₁` is not constant
    have hnc : ∃ t, height r e₁ t ≠ height r e₁ 0 := by
      by_contra hc
      push Not at hc
      have h0 := inner_deriv_eq_zero_of_const hr hc
      apply false_of_inner_deriv_ne_zero hr (e := e₂)
      intro t ht
      have hc0 : Real.cos (α t) = 0 := by
        have := h0 t; rw [hcos] at this
        exact (mul_eq_zero.1 this).resolve_left (hN0 t).ne'
      rw [hsin] at ht
      have := Real.sin_sq_add_cos_sq (α t)
      rcases mul_eq_zero.1 ht with h | h
      · exact (hN0 t).ne' h
      · rw [h, hc0] at this; norm_num at this
    have h2e := h2 e₁ hn₁ hnc
    -- every strict local maximum has `cos α = 0` and a fixed value of `sin α`
    set σ : ℝ := if StrictMono α then 1 else -1 with hσ
    have hmax : ∀ t, IsStrictLocalMaxAt (height r e₁) t →
        Real.cos (α t) = 0 ∧ Real.sin (α t) = σ := by
      intro t ht
      have hd : inner ℝ e₁ (deriv r t) = 0 :=
        (isLocalMax_of_isStrictLocalMaxAt ht).hasDerivAt_eq_zero (hasDerivAt_height hr e₁ t)
      have hc0 : Real.cos (α t) = 0 := by
        rw [hcos] at hd; exact (mul_eq_zero.1 hd).resolve_left (hN0 t).ne'
      refine ⟨hc0, ?_⟩
      have hsq := Real.sin_sq_add_cos_sq (α t)
      rw [hc0] at hsq
      -- the bad sign makes the height decrease just before `t`
      have hbad : Real.sin (α t) ≠ -σ := by
        intro hsσ
        unfold IsStrictLocalMaxAt at ht
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at ht
        obtain ⟨ε₁, hε₁, hε₁'⟩ := ht
        obtain ⟨ε₂, hε₂, hε₂'⟩ := Metric.eventually_nhds_iff.1
          ((hα.tendsto t).eventually (Metric.ball_mem_nhds _ Real.pi_pos))
        set m := min ε₁ ε₂ / 2 with hm
        have e1 := min_le_left ε₁ ε₂
        have e2 := min_le_right ε₁ ε₂
        have hm0 : 0 < m := by positivity
        have hlt : height r e₁ (t - m) < height r e₁ t :=
          hε₁' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
            (mem_compl_singleton_iff.2 (by linarith : t - m < t).ne)
        have hgt : height r e₁ t < height r e₁ (t - m) := by
          refine strictAntiOn_of_deriv_neg (convex_Icc (t - m) t)
            (fun y _ => (hasDerivAt_height hr e₁ y).continuousAt.continuousWithinAt)
            (fun y hy => ?_) (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith))
            (by linarith : t - m < t)
          rw [interior_Icc] at hy
          rw [(hasDerivAt_height hr e₁ y).deriv]
          have hyd : dist (α y) (α t) < π :=
            hε₂' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
          rw [Real.dist_eq, abs_lt] at hyd
          have hcy : Real.cos (α y) = -Real.sin (α t) * Real.sin (α y - α t) := by
            have : α y = α t + (α y - α t) := by ring
            rw [this, Real.cos_add, hc0]
            simp
          rw [hcos]
          refine mul_neg_of_pos_of_neg (hN0 y) ?_
          rw [hcy, hsσ, neg_neg]
          rcases hmono with hm' | hm'
          · have hlt' : α y < α t := hm' hy.2
            simp only [hσ, hm', ite_true, one_mul]
            exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
          · have hgt' : α t < α y := hm' hy.2
            have hnm : ¬ StrictMono α := fun h => by
              have := h hy.2; linarith
            simp only [hσ, hnm, ite_false, neg_one_mul, neg_neg_iff_pos]
            exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        linarith
      have hσ2 : σ = 1 ∨ σ = -1 := by rw [hσ]; split_ifs <;> simp
      have : Real.sin (α t) = 1 ∨ Real.sin (α t) = -1 := by
        have h' : (Real.sin (α t) - 1) * (Real.sin (α t) + 1) = 0 := by nlinarith
        rcases mul_eq_zero.1 h' with h | h
        · left; linarith
        · right; linarith
      rcases hσ2 with h | h <;> rcases this with h' | h' <;> rw [h] at hbad ⊢
      · exact h'
      · exact absurd h' (by simpa using hbad)
      · exact absurd h' (by simpa using hbad)
      · exact h'
    -- hence at most one strict local maximum in a period
    have hle : maxCount r e₁ ≤ 1 := by
      unfold maxCount
      rw [encard_le_one_iff]
      have hp := period_pos
      have key : ∀ a c, a ∈ Ico (0 : ℝ) period → c ∈ Ico (0 : ℝ) period → a < c →
          IsStrictLocalMaxAt (height r e₁) a → IsStrictLocalMaxAt (height r e₁) c → False := by
        intro a c ha hc hac ma mc
        obtain ⟨ca, sa⟩ := hmax a ma
        obtain ⟨cc, sc⟩ := hmax c mc
        have hcos1 : Real.cos (α c - α a) = 1 := by
          rw [Real.cos_sub, ca, cc, sa, sc]
          have hσ2 : σ = 1 ∨ σ = -1 := by rw [hσ]; split_ifs <;> simp
          rcases hσ2 with h | h <;> rw [h] <;> norm_num
        obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hcos1
        have hcl : c < a + period := by linarith [ha.1, hc.2]
        -- `0 < |α c - α a| < 2π`
        have hbound : 0 < |α c - α a| ∧ |α c - α a| < 2 * π := by
          rcases hmono with hm' | hm'
          · have h1 := hm' hac
            have h2' := hm' hcl
            have hrot' : α (a + period) - α a = 2 * π := by
              rcases hrot with h | h
              · exact h a
              · have := h a; have := hm' (show a < a + period by linarith)
                linarith [Real.pi_pos]
            rw [abs_of_pos (by linarith)]; constructor <;> linarith
          · have h1 := hm' hac
            have h2' := hm' hcl
            have hrot' : α (a + period) - α a = -(2 * π) := by
              rcases hrot with h | h
              · have := h a; have := hm' (show a < a + period by linarith)
                linarith [Real.pi_pos]
              · exact h a
            rw [abs_of_neg (by linarith)]; constructor <;> linarith
        rw [← hn, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at hbound
        have h1 : (0 : ℝ) < |(n : ℝ)| := pos_of_mul_pos_left hbound.1 (by positivity)
        have h2' : |(n : ℝ)| < 1 := by nlinarith [hbound.2]
        have : |n| < 1 := by exact_mod_cast (show ((|n| : ℤ) : ℝ) < 1 by push_cast; exact h2')
        have : 0 < |n| := by exact_mod_cast (show (0 : ℝ) < ((|n| : ℤ) : ℝ) by push_cast; exact h1)
        omega
      rintro a c ⟨ha, ma⟩ ⟨hc, mc⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact key a c ha hc h ma mc
      · exact key c a hc ha h mc ma
    have := h2e.trans hle
    norm_num at this

/-! ### The farthest point -/

/-- A smooth knot attains the maximum of `‖r t‖²` at some `t₀`. -/
private theorem exists_forall_norm_sq_le (hr : IsSmoothKnot r) :
    ∃ t₀, ∀ t, ‖r t‖ ^ 2 ≤ ‖r t₀‖ ^ 2 := by
  have hcont : Continuous fun t => ‖r t‖ ^ 2 :=
    (hr.smooth.continuous.norm).pow 2
  obtain ⟨t₀, -, ht₀⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.2 period_pos.le) (hcont.continuousOn (s := Icc 0 period))
  refine ⟨t₀, fun t => ?_⟩
  obtain ⟨s, hs, hrs⟩ := hr.periodic.exists_mem_Ico₀ period_pos t
  rw [hrs]
  exact ht₀ (Ico_subset_Icc_self hs)

/-- Under the two-maxima hypothesis, the height of a smooth knot in some nonzero direction has
three bumps in a period. -/
private theorem exists_hasThreeBumps (hr : IsSmoothKnot r)
    (h2 : ∀ v : Space, ‖v‖ = 1 → (∃ t, height r v t ≠ height r v 0) → 2 ≤ maxCount r v) :
    ∃ v : Space, v ≠ 0 ∧ HasThreeBumps (height r v) := by
  obtain ⟨t₀, hmax⟩ := exists_forall_norm_sq_le hr
  -- first and second order conditions at the farthest point from the origin
  have hf : ∀ t, HasDerivAt (fun t => ‖r t‖ ^ 2) (2 * inner ℝ (r t) (deriv r t)) t :=
    fun t => (hasDerivAt_curve hr t).norm_sq
  have hloc : IsLocalMax (fun t => ‖r t‖ ^ 2) t₀ := Filter.Eventually.of_forall hmax
  have hd1 : inner ℝ (r t₀) (deriv r t₀) = 0 := by
    have := hloc.hasDerivAt_eq_zero (hf t₀); linarith
  have hd2 : inner ℝ (r t₀) (deriv (deriv r) t₀) + ‖deriv r t₀‖ ^ 2 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hg : HasDerivAt (fun t => 2 * inner ℝ (r t) (deriv r t))
        (2 * (inner ℝ (r t₀) (deriv (deriv r) t₀) + ‖deriv r t₀‖ ^ 2)) t₀ := by
      have := ((hasDerivAt_curve hr t₀).inner ℝ (hasDerivAt_deriv_curve hr t₀)).const_mul 2
      rw [real_inner_self_eq_norm_sq] at this
      exact this
    obtain ⟨s, hs⟩ := (eventually_lt_of_deriv2_pos hf (by rw [hd1, mul_zero]) hg
      (by linarith)).exists
    linarith [hmax s]
  obtain ⟨B, hB, hB1, hB2⟩ := exists_unit_orthogonal (deriv r t₀) (deriv (deriv r) t₀)
  by_cases hconst : ∀ t, height r B t = height r B 0
  · exact hasThreeBumps_of_planar hr h2 hB hconst
  have hw1 : inner ℝ (-r t₀) (deriv r t₀) = 0 := by rw [inner_neg_left, hd1, neg_zero]
  have hw2 : 0 < inner ℝ (-r t₀) (deriv (deriv r) t₀) := by
    have hreg := hr.regular t₀
    unfold velocity at hreg
    have : 0 < ‖deriv r t₀‖ ^ 2 := by positivity
    rw [inner_neg_left]
    linarith
  by_cases hmB : IsStrictLocalMaxAt (height r B) t₀
  · exact hasThreeBumps_of_split hr h2 hB hmB hB1 hB2 hw1 hw2
  by_cases hmB' : IsStrictLocalMaxAt (height r (-B)) t₀
  · exact hasThreeBumps_of_split hr h2 (by rw [norm_neg, hB]) hmB'
      (by rw [inner_neg_left, hB1, neg_zero]) (by rw [inner_neg_left, hB2, neg_zero]) hw1 hw2
  by_cases hlow : ∃ᶠ c in 𝓝 t₀, height r B c < height r B t₀
  · exact hasThreeBumps_of_birth hr h2 hB hB1 hmB hlow
  -- otherwise `t₀` is a non-strict local minimum, so the height in the direction `B` is constant
  exfalso
  apply hconst
  rw [not_frequently] at hlow
  have hfr : ∃ᶠ s in 𝓝[≠] t₀, height r B s = height r B t₀ := by
    unfold IsStrictLocalMaxAt at hmB'
    rw [not_eventually] at hmB'
    refine (hmB'.and_eventually (nhdsWithin_le_nhds hlow)).mono fun s hs => ?_
    simp only [height_neg, neg_lt_neg_iff, not_lt] at hs
    exact le_antisymm hs.1 hs.2
  intro t
  rw [eq_of_frequently_eq (analyticOnNhd_height hr B) hfr t,
    eq_of_frequently_eq (analyticOnNhd_height hr B) hfr 0]

end Birth

/-- **A third maximum.** If, for every unit vector $v$ for which the height
$t \mapsto \langle v, r(t) \rangle$ of a smooth knot $r$ is nonconstant, that height has at least
two strict local maxima in $[0, 2\pi)$, then on a nonempty open set of unit vectors it has at least
three. -/
theorem exists_isOpen_three_le_maxCount {r : ℝ → Space} (hr : IsSmoothKnot r)
    (h2 : ∀ v : Space, ‖v‖ = 1 → (∃ t, height r v t ≠ height r v 0) → 2 ≤ maxCount r v) :
    ∃ U : Set (Metric.sphere (0 : Space) 1),
      IsOpen U ∧ U.Nonempty ∧ ∀ v ∈ U, 3 ≤ maxCount r (v : Space) := by
  obtain ⟨v, hv, h3⟩ := Birth.exists_hasThreeBumps hr h2
  exact Birth.exists_isOpen_of_hasThreeBumps hr hv h3

end MathlibExt.Geometry.FaryMilnor
