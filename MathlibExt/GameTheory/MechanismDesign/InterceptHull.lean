/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

@[expose] public section

/-! # Raising the intercept of a revenue curve: affine majorants with intercept at least `c`

For a curve `r` continuous on `[0, 1]` and a level `c`, `interceptHull r c` is the infimum of the
affine functions `x ↦ α x + β` with `β ≥ c` that dominate `r` on `[0, 1]`
(`interceptMajorants r c`). Only the inequalities below are proved: no minimality among concave
functions dominating `r` is claimed or used.

* `le_interceptHull`, `concaveOn_interceptHull`, `le_interceptHull_zero`: it dominates `r`, is
  concave on `[0, 1]`, and is at least `c` at `0`;
* `interceptHull_zero`: for `c > r(0)` its value at `0` is exactly `c` (for `c ≤ r(0)` it need
  not be);
* `abs_interceptHull_sub_le`: it is `1`-Lipschitz in `c` at every quantile, so for `q ∈ [0,
1]` its value depends
  continuously on the level.

The source raises the curve by a line segment from `(0, r(0) + Δ)` tangent to the curve
(Figure 6(a)); the infimum of majorants is this library's device for that raise, and the results
proved here concern only this affine-majorant construction.

Source: Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous
pricing", STOC 2019, arXiv:1811.00763v1, §4.3, Case I.1 (first bullet: raising the curve's
intercept).
-/

open Set Filter Topology

namespace MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw

variable {r : ℝ → ℝ} {c : ℝ}

/-- Affine majorants `x ↦ α x + β` of `r` on `[0, 1]` with intercept `β ≥ c`, as pairs `(α, β)`. -/
def interceptMajorants (r : ℝ → ℝ) (c : ℝ) : Set (ℝ × ℝ) :=
  {ab | c ≤ ab.2 ∧ ∀ x ∈ Icc (0 : ℝ) 1, r x ≤ ab.1 * x + ab.2}

/-- At `q`, the infimum of the values of the affine majorants of `r` on `[0, 1]`
with intercept at least `c`. -/
noncomputable def interceptHull (r : ℝ → ℝ) (c : ℝ) (q : ℝ) : ℝ :=
  sInf ((fun ab : ℝ × ℝ => ab.1 * q + ab.2) '' interceptMajorants r c)

/-- A continuous curve has an affine majorant on `[0, 1]` with intercept at least `c`. -/
theorem interceptMajorants_nonempty (hc : ContinuousOn r (Icc 0 1)) (c : ℝ) :
    (interceptMajorants r c).Nonempty := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨(0, max c B), le_max_left _ _, fun x hx => ?_⟩
  simp only [zero_mul, zero_add]
  exact ((le_abs_self _).trans (hB x hx)).trans (le_max_right _ _)

/-- At any `q ∈ [0, 1]`, the values of the admissible affine majorants are bounded below. -/
theorem bddBelow_interceptHull {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    BddBelow ((fun ab : ℝ × ℝ => ab.1 * q + ab.2) '' interceptMajorants r c) :=
  ⟨r q, by rintro _ ⟨ab, hab, rfl⟩; exact hab.2 q hq⟩

/-- If `r` is continuous on `[0, 1]`, the hull dominates `r` throughout that interval. -/
theorem le_interceptHull (hc : ContinuousOn r (Icc 0 1)) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    r q ≤ interceptHull r c q :=
  le_csInf ((interceptMajorants_nonempty hc c).image _)
    (by rintro _ ⟨ab, hab, rfl⟩; exact hab.2 q hq)

/-- At each `q ∈ [0, 1]`, the hull lies below every affine majorant of `r` on `[0, 1]`
whose intercept is at least `c`. -/
theorem interceptHull_le_line {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) {ab : ℝ × ℝ}
    (hab : ab ∈ interceptMajorants r c) :
    interceptHull r c q ≤ ab.1 * q + ab.2 :=
  csInf_le (bddBelow_interceptHull hq) ⟨ab, hab, rfl⟩

/-- If `r` is continuous on `[0, 1]`, the hull is concave on `[0, 1]`. -/
theorem concaveOn_interceptHull (hc : ContinuousOn r (Icc 0 1)) :
    ConcaveOn ℝ (Icc 0 1) (interceptHull r c) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy s t hs ht hst => ?_⟩
  simp only [smul_eq_mul]
  refine le_csInf ((interceptMajorants_nonempty hc c).image _) ?_
  rintro _ ⟨ab, hab, rfl⟩
  have h1 := interceptHull_le_line hx hab
  have h2 := interceptHull_le_line hy hab
  have e : ab.1 * (s * x + t * y) + ab.2 = s * (ab.1 * x + ab.2) + t * (ab.1 * y + ab.2) := by
    have : ab.2 = (s + t) * ab.2 := by rw [hst, one_mul]
    linear_combination this
  change s * interceptHull r c x + t * interceptHull r c y ≤ ab.1 * (s * x + t * y) + ab.2
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 hs) (mul_le_mul_of_nonneg_left h2 ht)

/-- If `r` is continuous on `[0, 1]`, the hull has value at least `c` at `0`. -/
theorem le_interceptHull_zero (hc : ContinuousOn r (Icc 0 1)) : c ≤ interceptHull r c 0 :=
  le_csInf ((interceptMajorants_nonempty hc c).image _) (by
    rintro _ ⟨ab, hab, rfl⟩; simpa using hab.1)

/-- For continuous `r` on `[0, 1]` and `c > r(0)`, `interceptHull r c 0 = c`. -/
theorem interceptHull_zero (hc : ContinuousOn r (Icc 0 1)) (hcr : r 0 < c) :
    interceptHull r c 0 = c := by
  refine le_antisymm ?_ (le_interceptHull_zero hc)
  -- near `0`, `r < c`
  have hev : ∀ᶠ x in 𝓝[Icc 0 1] (0 : ℝ), r x < c := (hc 0 ⟨le_rfl, zero_le_one⟩).eventually
    (gt_mem_nhds hcr)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨x₀, hx₀, hx₀r⟩ := hev
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  set x₁ := min x₀ 1 / 2
  have hx₁ : 0 < x₁ := by positivity
  set α := |B - c| / x₁
  have hα : 0 ≤ α := by positivity
  have hmaj : (α, c) ∈ interceptMajorants r c := by
    refine ⟨le_rfl, fun x hx => ?_⟩
    simp only
    by_cases hxs : x < x₀
    · have := hx₀r (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; exact hxs) hx
      nlinarith [mul_nonneg hα hx.1]
    · push Not at hxs
      have hx1 : x₁ ≤ x := by
        have hm : 0 < min x₀ 1 := lt_min hx₀ one_pos
        have : x₁ ≤ x₀ := by
          simp only [x₁]; linarith [min_le_left x₀ 1]
        linarith
      have hrB : r x ≤ B := (le_abs_self _).trans (hB x hx)
      have : |B - c| ≤ α * x := by
        simp only [α]
        rw [div_mul_eq_mul_div, le_div_iff₀ hx₁]
        exact mul_le_mul_of_nonneg_left hx1 (abs_nonneg _)
      linarith [le_abs_self (B - c)]
  have := interceptHull_le_line (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) hmaj
  simp only [mul_zero, zero_add] at this
  exact this

/-- For continuous `r` on `[0, 1]` and `q ∈ [0, 1]`, changing the intercept threshold from
`c` to `c′` changes the hull at `q` by at most `|c - c′|`. -/
theorem abs_interceptHull_sub_le (hc : ContinuousOn r (Icc 0 1)) {c c' q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) :
    |interceptHull r c q - interceptHull r c' q| ≤ |c - c'| := by
  have key : ∀ c₁ c₂ : ℝ, interceptHull r c₂ q ≤ interceptHull r c₁ q + |c₁ - c₂| := by
    intro c₁ c₂
    have hle : ∀ ab ∈ interceptMajorants r c₁,
        interceptHull r c₂ q - |c₁ - c₂| ≤ ab.1 * q + ab.2 := by
      intro ab hab
      have hmaj : (ab.1, ab.2 + |c₁ - c₂|) ∈ interceptMajorants r c₂ :=
        ⟨by linarith [hab.1, le_abs_self (c₂ - c₁), abs_sub_comm c₁ c₂],
          fun x hx => by linarith [hab.2 x hx, abs_nonneg (c₁ - c₂)]⟩
      have := interceptHull_le_line hq hmaj
      simp only at this
      linarith
    have : interceptHull r c₂ q - |c₁ - c₂| ≤ interceptHull r c₁ q :=
      le_csInf ((interceptMajorants_nonempty hc c₁).image _)
        (by rintro _ ⟨ab, hab, rfl⟩; exact hle ab hab)
    linarith
  rw [abs_le]
  constructor
  · have := key c c'; linarith
  · have := key c' c; rw [abs_sub_comm] at this; linarith

end MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw
