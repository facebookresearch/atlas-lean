/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.FaryMilnor.Birth.Bumps

/-!
# Creating a third maximum by tilting the direction

Let `r` be a smooth knot and `h = ⟪v₀, r⟫` a height with a critical point `t₀`. Tilting `v₀` to
`v₀ + δ w` for a small `δ > 0` keeps every bump of `h` and changes `h` near `t₀`:

* (birth) if `t₀` is neither a strict local maximum nor a local minimum of `h`, tilting along
  `±r'(t₀)` makes the derivative at `t₀` nonzero with the sign that creates a new bump at `t₀`;
* (split) if `t₀` is a strict local maximum with `h''(t₀) = 0`, tilting along a `w` with
  `⟪w, r'(t₀)⟫ = 0 < ⟪w, r''(t₀)⟫` turns `t₀` into a strict local minimum between two bumps.

In both cases, if every height in a unit direction with a nonconstant height has two strict local
maxima in a period, the tilted height has three bumps in a period.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped Real
open MathlibExt.Geometry.FaryMilnorWanted.Geometry.FaryMilnorProblem

namespace MathlibExt.Geometry.FaryMilnor.Birth

variable {r : ℝ → Space}

/-! ### Calculus facts -/

/-- A smooth knot is of class `C²`. -/
theorem contDiff_two (hr : IsSmoothKnot r) : ContDiff ℝ (1 + 1) r :=
  hr.smooth.of_le le_top

/-- A smooth knot has derivative `r'(t)` at every `t`. -/
theorem hasDerivAt_curve (hr : IsSmoothKnot r) (t : ℝ) : HasDerivAt r (deriv r t) t :=
  ((contDiff_two hr).differentiable (by norm_num) t).hasDerivAt

/-- The velocity of a smooth knot has derivative `r''(t)` at every `t`. -/
theorem hasDerivAt_deriv_curve (hr : IsSmoothKnot r) (t : ℝ) :
    HasDerivAt (deriv r) (deriv (deriv r) t) t :=
  (((contDiff_succ_iff_deriv.1 (contDiff_two hr)).2.2.differentiable (by norm_num)) t).hasDerivAt

/-- The height `⟪v, r⟫` of a smooth knot has derivative `⟪v, r'(t)⟫` at every `t`. -/
theorem hasDerivAt_height (hr : IsSmoothKnot r) (v : Space) (t : ℝ) :
    HasDerivAt (height r v) (inner ℝ v (deriv r t)) t := by
  have := (hasDerivAt_const t v).inner ℝ (hasDerivAt_curve hr t)
  simp only [inner_zero_left, add_zero] at this
  exact this

/-- The derivative `⟪v, r'⟫` of a height of a smooth knot has derivative `⟪v, r''(t)⟫`. -/
theorem hasDerivAt_inner_deriv (hr : IsSmoothKnot r) (v : Space) (t : ℝ) :
    HasDerivAt (fun s => inner ℝ v (deriv r s)) (inner ℝ v (deriv (deriv r) t)) t := by
  have := (hasDerivAt_const t v).inner ℝ (hasDerivAt_deriv_curve hr t)
  simp only [inner_zero_left, add_zero] at this
  exact this

/-- A function with positive derivative at `x` is below `g x` just to the left of `x` and above
`g x` just to the right. -/
theorem eventually_lt_of_hasDerivAt_pos {g : ℝ → ℝ} {b x : ℝ} (hg : HasDerivAt g b x)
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
theorem eventually_lt_of_hasDerivAt_neg {g : ℝ → ℝ} {b x : ℝ} (hg : HasDerivAt g b x)
    (hb : b < 0) : ∀ᶠ y in 𝓝[≠] x, (y < x → g x < g y) ∧ (x < y → g y < g x) := by
  filter_upwards [eventually_lt_of_hasDerivAt_pos hg.neg (neg_pos.2 hb)] with y hy
  exact ⟨fun h => neg_lt_neg_iff.1 (hy.1 h), fun h => neg_lt_neg_iff.1 (hy.2 h)⟩

/-- If `f` has derivative `f'` everywhere and `f' > 0` on `(x, y)`, then `f x < f y`. -/
theorem lt_of_deriv_pos_Ioo {f f' : ℝ → ℝ} (hf : ∀ z, HasDerivAt f (f' z) z) {x y : ℝ}
    (hxy : x < y) (hpos : ∀ z ∈ Ioo x y, 0 < f' z) : f x < f y := by
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope f f' hxy
    (fun z _ => (hf z).continuousAt.continuousWithinAt) (fun z _ => hf z)
  have := hpos c hc
  rw [hc', lt_div_iff₀ (by linarith)] at this
  linarith

/-- If `f` has derivative `f'` everywhere and `f' < 0` on `(x, y)`, then `f y < f x`. -/
theorem lt_of_deriv_neg_Ioo {f f' : ℝ → ℝ} (hf : ∀ z, HasDerivAt f (f' z) z) {x y : ℝ}
    (hxy : x < y) (hneg : ∀ z ∈ Ioo x y, f' z < 0) : f y < f x := by
  have := lt_of_deriv_pos_Ioo (f := fun z => -f z) (f' := fun z => -f' z)
    (fun z => (hf z).neg) hxy (fun z hz => neg_pos.2 (hneg z hz))
  linarith

/-- Second derivative test, strict form: if `f` has derivative `f'` everywhere, `f'(x) = 0` and
`f'` has positive derivative at `x`, then `x` is a strict local minimum of `f`. -/
theorem eventually_lt_of_deriv2_pos {f f' : ℝ → ℝ} (hf : ∀ z, HasDerivAt f (f' z) z) {x b : ℝ}
    (h0 : f' x = 0) (h2 : HasDerivAt f' b x) (hb : 0 < b) : ∀ᶠ y in 𝓝[≠] x, f x < f y := by
  have h := eventually_lt_of_hasDerivAt_pos h2 hb
  rw [h0, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, hε'⟩ := h
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨ε, hε, fun y hy hyx => ?_⟩
  rw [Real.dist_eq] at hy
  have hmem : ∀ z, |z - x| < ε → z ≠ x → z ∈ ({x}ᶜ : Set ℝ) := fun z _ hz => hz
  rcases lt_or_gt_of_ne (show y ≠ x from hyx) with hlt | hgt
  · refine lt_of_deriv_neg_Ioo hf hlt fun z hz => ?_
    have hzx : |z - x| < ε := by rw [abs_lt] at hy ⊢; constructor <;> linarith [hz.1, hz.2]
    exact (hε' (by rwa [Real.dist_eq]) (hmem z hzx hz.2.ne)).1 hz.2
  · refine lt_of_deriv_pos_Ioo hf hgt fun z hz => ?_
    have hzx : |z - x| < ε := by rw [abs_lt] at hy ⊢; constructor <;> linarith [hz.1, hz.2]
    exact (hε' (by rwa [Real.dist_eq]) (hmem z hzx hz.1.ne')).2 hz.1

/-! ### Bumps near a point -/

/-- A strict local maximum `a` of `f` is the peak of a bump inside `(a - ε, a + ε)`. -/
theorem exists_isBump_of_isStrictLocalMaxAt {f : ℝ → ℝ} {a ε : ℝ}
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
theorem exists_isBump_of_hasDerivAt {g : ℝ → ℝ} {b x c₀ ε : ℝ} (hg : HasDerivAt g b x)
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
theorem eventually_height_lt {v w : Space} {p q : ℝ} (h : height r v p < height r v q) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), height r (v + δ • w) p < height r (v + δ • w) q := by
  simp only [height_add, height_smul]
  refine Tendsto.eventually_lt ?_ ?_ (by simpa using h) <;>
    exact ((continuous_const.add (continuous_id.mul continuous_const)).tendsto' _ _ (by simp))

/-- A bump of the height in the direction `v` persists for the heights in the directions
`v + δ w` with `δ` near `0`. -/
theorem IsBump.eventually_tilt {v w : Space} {c a d : ℝ} (h : IsBump (height r v) c a d) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), IsBump (height r (v + δ • w)) c a d := by
  filter_upwards [eventually_height_lt (w := w) h.2.2.1, eventually_height_lt (w := w) h.2.2.2]
    with δ h1 h2
  exact ⟨h.1, h.2.1, h1, h2⟩

/-- A property that holds for all `δ` near `0` holds for some `δ > 0`. -/
theorem exists_pos_of_eventually {p : ℝ → Prop} (h : ∀ᶠ δ in 𝓝 (0 : ℝ), p δ) :
    ∃ δ, 0 < δ ∧ p δ := by
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨ε / 2, by positivity, hε' ?_⟩
  rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith

/-- The direction `v + δ w` is nonzero for `δ` near `0` when `v ≠ 0`. -/
theorem eventually_ne_zero_tilt {v : Space} (hv : v ≠ 0) (w : Space) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), v + δ • w ≠ 0 :=
  (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually_ne
    (by simpa using hv)

/-! ### Two maxima of a height -/

/-- Two distinct strict local maxima in `[0, 2π)` of a `2π`-periodic function `f`, given that
`f` has at least two. -/
theorem exists_two_of_two_le {f : ℝ → ℝ}
    (h : 2 ≤ {t ∈ Ico (0 : ℝ) period | IsStrictLocalMaxAt f t}.encard) :
    ∃ x y, x ∈ Ico (0 : ℝ) period ∧ y ∈ Ico (0 : ℝ) period ∧ x ≠ y ∧
      IsStrictLocalMaxAt f x ∧ IsStrictLocalMaxAt f y := by
  obtain ⟨x, y, hx, hy, hxy⟩ := one_lt_encard_iff.1 (lt_of_lt_of_le (by norm_num) h)
  exact ⟨x, y, hx.1, hy.1, hxy, hx.2, hy.2⟩

/-- A strict local maximum `x` of a `2π`-periodic function, not congruent to `t₀` modulo `2π`,
has a representative in `(t₀, t₀ + 2π)` that is again a strict local maximum. -/
theorem exists_rep_of_isStrictLocalMaxAt {f : ℝ → ℝ} (hper : Function.Periodic f period)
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

/-- Two points of `[0, 2π)` congruent modulo `2π` are equal. -/
theorem eq_of_mem_Ico_of_eq_add {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) period)
    (hy : y ∈ Ico (0 : ℝ) period) {n : ℤ} (h : x = y + n * period) : x = y := by
  have hp := period_pos
  have h1 : (n : ℝ) < 1 := by
    by_contra h'; push Not at h'; nlinarith [hx.2, hy.1]
  have h2 : (-1 : ℝ) < n := by
    by_contra h'; push Not at h'; nlinarith [hx.1, hy.2]
  have : n = 0 := by
    have : n < 1 := by exact_mod_cast h1
    have : -1 < n := by exact_mod_cast h2
    omega
  subst this; simpa using h

/-! ### Birth -/

/-- Birth of a bump, the ordered case: `t₀ < a₁ < a₂ < t₀ + 2π`. -/
theorem hasThreeBumps_of_birth_ordered (hr : IsSmoothKnot r) {v₀ : Space} (hv₀ : v₀ ≠ 0)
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
theorem hasThreeBumps_of_birth (hr : IsSmoothKnot r)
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
  · exact absurd (eq_of_mem_Ico_of_eq_add hx hy (n := n - m) (by push_cast; linarith)) hxy
  · exact hasThreeBumps_of_birth_ordered hr hv₀' hcrit hlow mb ma hb.1 hgt ha.2

/-! ### Split -/

/-- **Splitting a degenerate maximum.** Let `r` be a smooth knot such that every unit direction
with a nonconstant height has at least two strict local maxima of the height in `[0, 2π)`. If
`t₀` is a strict local maximum of the height in a unit direction `v₀` with
`⟪v₀, r'(t₀)⟫ = ⟪v₀, r''(t₀)⟫ = 0`, and `w` satisfies `⟪w, r'(t₀)⟫ = 0 < ⟪w, r''(t₀)⟫`, then the
height in some nonzero direction has three bumps in a period. -/
theorem hasThreeBumps_of_split (hr : IsSmoothKnot r)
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
    exact hxy (eq_of_mem_Ico_of_eq_add hx hy (n := n - m) (by push_cast; linarith))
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

end MathlibExt.Geometry.FaryMilnor.Birth
