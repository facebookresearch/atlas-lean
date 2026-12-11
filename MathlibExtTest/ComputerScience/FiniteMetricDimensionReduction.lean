/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ComputerScience.FiniteMetricDimensionReduction
import Mathlib.Tactic.NormNum

/-! Tests of least and worst-case dimensions, including an equilateral triangle at positive error. -/

namespace MetricEmbedding.Tests

open scoped ENNReal

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
private noncomputable def point (i : Fin 3) : E 3 := EuclideanSpace.single i 1
private noncomputable def triangle : Finset (E 3) := Finset.univ.image point

private theorem squared (i j : Fin 3) (h : i ≠ j) : ‖point i - point j‖ ^ 2 = 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  fin_cases i <;> fin_cases j <;> first | contradiction |
    norm_num [point, Fin.sum_univ_three, WithLp.ofLp_sub]

private theorem triangle_card : triangle.card = 3 := by
  have inj : Function.Injective point := by
    intro i j e
    by_contra ne
    have := squared i j ne
    simp [e] at this
  simp [triangle, Finset.card_image_of_injective _ inj]

private noncomputable def vertex (i : Fin 3) : triangle := ⟨point i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

-- The three unit coordinate vectors are pairwise at squared distance two. At tolerance 1/4,
-- a line embedding would have three real coordinates all pairwise more than one and less than
-- two apart. The two smaller gaps already add up to more than two.
private theorem no_line : 1 ∉ admissibleDimensions triangle (1/4) := by
  rintro ⟨f, hf⟩
  let t (i : Fin 3) := (f (vertex i)) 0
  have gap (i j : Fin 3) (ne : i ≠ j) : 1 < |t i - t j| ∧ |t i - t j| < 2 := by
    obtain ⟨l, u⟩ := hf (vertex i) (vertex j)
    change (1 - 1 / 4 : ℝ) * ‖point i - point j‖ ^ 2 ≤ _ at l
    change _ ≤ (1 + 1 / 4 : ℝ) * ‖point i - point j‖ ^ 2 at u
    rw [squared i j ne, EuclideanSpace.real_norm_sq_eq] at l u
    simp only [Fin.sum_univ_one, WithLp.ofLp_sub, Pi.sub_apply] at l u
    change _ ≤ (t i - t j) ^ 2 at l
    change (t i - t j) ^ 2 ≤ _ at u
    rw [← sq_abs (t i - t j)] at l u
    constructor <;> nlinarith [abs_nonneg (t i - t j)]
  obtain ⟨hab, hab'⟩ := gap 0 1 (by decide)
  obtain ⟨hbc, hbc'⟩ := gap 1 2 (by decide)
  obtain ⟨hac, hac'⟩ := gap 0 2 (by decide)
  rcases le_total (t 0) (t 1) with ab | ab <;> rcases le_total (t 1) (t 2) with bc | bc <;>
    rcases le_total (t 0) (t 2) with ac | ac <;>
    simp_all only [abs_of_nonneg, abs_of_nonpos, sub_nonneg, sub_nonpos] <;> linarith

private theorem triangle_two : leastDimension triangle (1/4) = 2 := by
  have bound := leastDimension_le_affine triangle (ε := 1/4) (by norm_num)
  rw [triangle_card] at bound
  have nn : leastDimension triangle (1/4) ≠ 0 := by
    rw [ne_eq, leastDimension_eq_zero_iff triangle (by norm_num) (by norm_num), triangle_card]
    decide
  have one : leastDimension triangle (1/4) ≠ 1 := by
    intro h
    have mem := (leastDimension_isLeast triangle (ε := 1/4) (by norm_num)).1
    exact no_line (h ▸ mem)
  omega

-- The triangle attains the worst dimension, even among all triples of points in three-space.
example : worstDimension 3 3 (1/4) = 2 := by
  have h := worstDimension_isGreatest (ε := 1/4) (by norm_num) ⟨triangle, triangle_card⟩
  obtain ⟨S, card, eq⟩ := h.1
  have hi := leastDimension_le_affine S (ε := 1/4) (by norm_num)
  have lo := h.2 (show 2 ∈ _ from ⟨triangle, triangle_card, triangle_two.symm⟩)
  omega

-- At tolerance one the lower inequality vanishes: the same triangle can now collapse.
example : leastDimension triangle 1 = 0 := by
  apply Nat.eq_zero_of_le_zero ((leastDimension_isLeast triangle zero_le_one).2 ?_)
  exact ⟨fun _ ↦ 0, fun x y ↦ by simp⟩

-- The full package permits an empty source set and target dimension zero.
example : (distortionAndDimensionReduction Unit Unit).2.1 0 ∅ (1/2) = 0 := by
  exact (leastDimension_eq_zero_iff _ (by norm_num) (by norm_num)).2 (by simp)

-- No injective embedding from two distinct points into a singleton: the infimum is top.
example : (distortionAndDimensionReduction ℝ Unit).1.val = ⊤ := by
  change sInf _ = ⊤
  apply top_unique; apply le_sInf
  rintro δ ⟨D, f, h, rfl⟩
  exact False.elim ((by norm_num : (0 : ℝ) ≠ 1) (h.1 (Subsingleton.elim (f 0) (f 1))))

end MetricEmbedding.Tests
