/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.FaryMilnor.Defs

/-!
# Robust strict local maxima of the heights of a smooth knot

A *bump* of a real function `f` is a triple `c < a < d` with `f c < f a` and `f d < f a`. For a
real-analytic `f`, every bump contains a strict local maximum (a local maximum of a nonconstant
analytic function is strict). Three bumps in disjoint windows inside one period therefore give
three strict local maxima of a `2π`-periodic analytic function in `[0, 2π)`. The defining
inequalities of a bump involve finitely many values of the height `⟪v, r t⟫`, so they persist for
all directions near `v`: three bumps of one height of a smooth knot give a nonempty open set of
unit directions with at least three strict local maxima.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped Real
open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem

namespace MathlibExt.Geometry.FaryMilnor.Birth

variable {r : ℝ → Space}

/-- A real function `f` has a **bump** on `(c, d)` with peak `a` when `c < a < d`, `f c < f a`
and `f d < f a`. -/
def IsBump (f : ℝ → ℝ) (c a d : ℝ) : Prop :=
  c < a ∧ a < d ∧ f c < f a ∧ f d < f a

/-- A real function `f` has **three bumps in a period** when it has bumps on three intervals
`(c₁, d₁)`, `(c₂, d₂)`, `(c₃, d₃)` with `d₁ ≤ c₂`, `d₂ ≤ c₃` and `d₃ ≤ c₁ + 2π`. -/
def HasThreeBumps (f : ℝ → ℝ) : Prop :=
  ∃ c₁ a₁ d₁ c₂ a₂ d₂ c₃ a₃ d₃ : ℝ, IsBump f c₁ a₁ d₁ ∧ d₁ ≤ c₂ ∧ IsBump f c₂ a₂ d₂ ∧
    d₂ ≤ c₃ ∧ IsBump f c₃ a₃ d₃ ∧ d₃ ≤ c₁ + period

/-- The period `2π` of a parametrised knot is positive. -/
theorem period_pos : 0 < period := by
  unfold period; positivity

/-- The height of a smooth knot in any direction is real-analytic at every point. -/
theorem analyticAt_height (hr : IsSmoothKnot r) (v : Space) (t : ℝ) :
    AnalyticAt ℝ (height r v) t :=
  ((innerSL ℝ v).analyticAt (r t)).comp (hr.smooth.contDiffAt.analyticAt)

/-- The height of a smooth knot in any direction is `2π`-periodic. -/
theorem periodic_height (hr : IsSmoothKnot r) (v : Space) :
    Function.Periodic (height r v) period := fun t => by
  simp only [height, hr.periodic t]

/-- The height in a positive multiple of a direction is the same multiple of the height. -/
theorem height_smul (r : ℝ → Space) (a : ℝ) (v : Space) (t : ℝ) :
    height r (a • v) t = a * height r v t := by
  simp [height, real_inner_smul_left]

/-- The height in a sum of directions is the sum of the heights. -/
theorem height_add (r : ℝ → Space) (v w : Space) (t : ℝ) :
    height r (v + w) t = height r v t + height r w t := by
  simp [height, inner_add_left]

/-- The height in the opposite direction is the opposite of the height. -/
theorem height_neg (r : ℝ → Space) (v : Space) (t : ℝ) :
    height r (-v) t = -height r v t := by
  simp [height, inner_neg_left]

/-- A real function, analytic at every point, that takes the value `f t` at points arbitrarily
close to but distinct from `t` is constant. -/
theorem eq_of_frequently_eq {f : ℝ → ℝ} (hf : ∀ x, AnalyticAt ℝ f x) {t : ℝ}
    (h : ∃ᶠ s in 𝓝[≠] t, f s = f t) (x : ℝ) : f x = f t := by
  have hev : f =ᶠ[𝓝 t] fun _ => f t :=
    ((hf t).frequently_eq_iff_eventually_eq analyticAt_const).1 h
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (U := univ) (fun x _ => hf x)
    (fun _ _ => analyticAt_const) isPreconnected_univ (mem_univ t) hev (mem_univ x)

/-- A bump of a real function that is analytic at every point contains a strict local
maximum. -/
theorem IsBump.exists_isStrictLocalMaxAt {f : ℝ → ℝ} (hf : ∀ x, AnalyticAt ℝ f x)
    {c a d : ℝ} (h : IsBump f c a d) : ∃ t ∈ Ioo c d, IsStrictLocalMaxAt f t := by
  obtain ⟨hca, had, hc, hd⟩ := h
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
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
theorem IsStrictLocalMaxAt.add_of_forall {f : ℝ → ℝ} {c t : ℝ} (hc : ∀ x, f (x + c) = f x)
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

/-- If a `2π`-periodic function, analytic at every point, has three bumps in a period, then it
has at least three strict local maxima in `[0, 2π)`. -/
theorem HasThreeBumps.three_le_encard {f : ℝ → ℝ} (hf : ∀ x, AnalyticAt ℝ f x)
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
theorem exists_isOpen_of_hasThreeBumps (hr : IsSmoothKnot r) {v : Space}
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
    exact HasThreeBumps.three_le_encard (analyticAt_height hr _) (periodic_height hr _)
      ⟨c₁, a₁, d₁, c₂, a₂, d₂, c₃, a₃, d₃, ⟨h₁.1, h₁.2.1, p₁, q₁⟩, h12,
        ⟨h₂.1, h₂.2.1, p₂, q₂⟩, h23, ⟨h₃.1, h₃.2.1, p₃, q₃⟩, h31⟩

end MathlibExt.Geometry.FaryMilnor.Birth
