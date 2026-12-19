/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# A four-observation test for a common slope with a Lipschitz offset

The real input `x` carries one shared slope. The other input `z` contributes a Lipschitz
function on a pseudometric space. Eliminating this function gives one linear constraint
on the slope per ordered pair. If two real inputs differ, reversing their order supplies
both a lower and an upper bound. This allows arbitrary families without an a priori
bound on the slope.
-/

public section

namespace MathlibExt.Analysis.Approximation

open scoped NNReal

variable {I X : Type*} [PseudoMetricSpace X]

private theorem slope_constraint {K : ℝ≥0} {g : X → ℝ} (hg : LipschitzWith K g)
    {a u v l r : ℝ} {s t : X} (hl : l ≤ a * u + g s) (hr : a * v + g t ≤ r) :
    l - r - K * dist s t ≤ a * (u - v) := by
  have h := hg.dist_le_mul s t
  rw [Real.dist_eq] at h
  linarith only [hl, hr, (le_abs_self _).trans h]

/-- At a fixed real slope `a`, interval observations on pairs `(x i, z i)` can be met by
`a * x i + g (z i)` with a global `K`-Lipschitz real offset `g` on a pseudometric space
if and only if each ordered pair satisfies the corresponding difference inequality.
The observations can repeat and the index type can be empty or infinite. -/
theorem exists_lipschitz_offset_iff (x : I → ℝ) (z : I → X) (L U : I → ℝ) (K : ℝ≥0) (a : ℝ) :
    (∃ g : X → ℝ, LipschitzWith K g ∧
      ∀ i, L i ≤ a * x i + g (z i) ∧ a * x i + g (z i) ≤ U i) ↔
    ∀ i j, L i - U j - K * dist (z i) (z j) ≤ a * (x i - x j) := by
  constructor
  · rintro ⟨g, hg, h⟩ i j
    exact slope_constraint hg (h i).1 (h j).2
  · intro h
    rcases isEmpty_or_nonempty I with he | hn
    · exact ⟨fun _ => 0, (LipschitzWith.const _).weaken zero_le, fun i => isEmptyElim i⟩
    let cone (y : X) (i : I) := L i - a * x i - K * dist (z i) y
    let g (y : X) := sSup (Set.range (cone y))
    have upper (y : X) (j i : I) : cone y i ≤ U j - a * x j + K * dist y (z j) := by
      unfold cone
      have ht := mul_le_mul_of_nonneg_left (dist_triangle (z i) y (z j)) K.coe_nonneg
      linarith only [h i j, ht]
    have below (y : X) (i : I) : cone y i ≤ g y := by
      apply le_csSup _ (Set.mem_range_self i)
      refine ⟨U i - a * x i + K * dist y (z i), ?_⟩
      rintro _ ⟨j, rfl⟩
      exact upper y i j
    refine ⟨g, LipschitzWith.of_le_add_mul K ?_, fun i => ?_⟩
    · intro y t
      refine csSup_le (Set.range_nonempty (cone y)) ?_
      rintro _ ⟨i, rfl⟩
      have ht := mul_le_mul_of_nonneg_left (dist_triangle (z i) y t) K.coe_nonneg
      have hb := below t i
      unfold cone at hb ⊢
      linarith only [ht, hb]
    · have hl := below (z i) i
      simp only [cone, dist_self, mul_zero, sub_zero] at hl
      have hu : g (z i) ≤ U i - a * x i := by
        refine csSup_le (Set.range_nonempty (cone (z i))) ?_
        rintro _ ⟨j, rfl⟩
        simpa using upper (z i) i j
      constructor <;> linarith

/-- An arbitrary family of interval observations has a common real slope and a global
`K`-Lipschitz offset on a pseudometric space exactly when every four observations have
such a fit. Indices in the quadruple may repeat. Both the slope and the offset may depend
on the quadruple in the local test. -/
theorem exists_common_slope_iff_four (x : I → ℝ) (z : I → X) (L U : I → ℝ) (K : ℝ≥0) :
    (∃ (a : ℝ) (g : X → ℝ), LipschitzWith K g ∧
      ∀ i, L i ≤ a * x i + g (z i) ∧ a * x i + g (z i) ≤ U i) ↔
    ∀ i j k l : I, ∃ (a : ℝ) (g : X → ℝ), LipschitzWith K g ∧
      ∀ t, t = i ∨ t = j ∨ t = k ∨ t = l →
        L t ≤ a * x t + g (z t) ∧ a * x t + g (z t) ≤ U t := by
  constructor
  · rintro ⟨a, g, hg, h⟩ i j k l
    exact ⟨a, g, hg, fun t _ => h t⟩
  · intro h
    let c (i j : I) := L i - U j - K * dist (z i) (z j)
    have two (i j k l : I) : ∃ a : ℝ, c i j ≤ a * (x i - x j) ∧ c k l ≤ a * (x k - x l) := by
      obtain ⟨a, g, hg, hf⟩ := h i j k l
      exact ⟨a, slope_constraint hg (hf i (by simp)).1 (hf j (by simp)).2,
        slope_constraint hg (hf k (by simp)).1 (hf l (by simp)).2⟩
    have tie (i j : I) (he : x i = x j) : c i j ≤ 0 := by
      obtain ⟨a, ha, _⟩ := two i j i j
      simpa [he] using ha
    by_cases varies : ∃ i j, x j < x i
    · obtain ⟨u, v, huv⟩ := varies
      let S := {r : ℝ | ∃ i j, x j < x i ∧ r = c i j / (x i - x j)}
      have ne : S.Nonempty := ⟨_, u, v, huv, rfl⟩
      have cap (k l : I) (hkl : x k < x l) : -c k l / (x l - x k) ∈ upperBounds S := by
        rintro _ ⟨i, j, hij, rfl⟩
        obtain ⟨a, ha, hb⟩ := two i j k l
        exact ((div_le_iff₀ (sub_pos.mpr hij)).mpr ha).trans
          ((le_div_iff₀ (sub_pos.mpr hkl)).mpr (by linarith only [hb]))
      have bound : BddAbove S := ⟨_, cap v u huv⟩
      refine ⟨sSup S, (exists_lipschitz_offset_iff x z L U K _).mpr ?_⟩
      intro i j
      change c i j ≤ sSup S * (x i - x j)
      rcases lt_trichotomy (x i) (x j) with hlt | he | hgt
      · have hu := (le_div_iff₀ (sub_pos.mpr hlt)).mp (csSup_le ne (cap i j hlt))
        linarith only [hu]
      · simpa [he] using tie i j he
      · exact (div_le_iff₀ (sub_pos.mpr hgt)).mp (le_csSup bound ⟨i, j, hgt, rfl⟩)
    · refine ⟨0, (exists_lipschitz_offset_iff x z L U K 0).mpr ?_⟩
      intro i j
      have he : x i = x j := le_antisymm (not_lt.mp (fun hlt => varies ⟨i, j, hlt⟩))
        (not_lt.mp (fun hlt => varies ⟨j, i, hlt⟩))
      rw [zero_mul]
      exact tie i j he

end MathlibExt.Analysis.Approximation
