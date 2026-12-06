/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`ComparatorChallenges/F_EhrhartVolumeInequality.lean`, lines 15–22, in `openai/ten-proofs` at
`94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6`.
Copyright holder: not separately identified in the source file or its repository license.
Licensed under the Apache License, Version 2.0
(https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/LICENSE).
Authors: OpenAI (project attribution; no individual authors named in the source).
Adapted portions: the solid simplex description, the coordinate formula for the dilation,
and the definition of the centered simplex as the image of the solid simplex.
-/

module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Topology.Algebra.Ring.Real

import Mathlib.Topology.Order.Compact

/-!
# The centered dilation of the standard simplex

The solid standard simplex in `Fin n → ℝ` has nonnegative coordinates with sum at most one.
Its centered dilation scales by `n + 1` and subtracts the all-ones vector. The resulting
simplex is compact and convex, and contains the origin in its interior.

## References

* [Ten Proofs, Ehrhart volume inequality comparator, lines 15–22](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/F_EhrhartVolumeInequality.lean#L15-L22)
-/

@[expose] public section

open Set
open scoped BigOperators

namespace MathlibExt.Geometry.CenteredSimplex

noncomputable section

/-- The solid standard simplex: nonnegative coordinates with total sum at most one. -/
def solidSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  Ici 0 ∩ {x | ∑ i, x i ≤ 1}

/-- Membership in the solid standard simplex is given by the coordinate and sum bounds. -/
lemma mem_solidSimplex_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ solidSimplex n ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 :=
  Iff.rfl

/-- Multiplication by `n + 1` followed by translation by the negative all-ones vector. -/
def dilation (n : ℕ) : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ) :=
  (LinearEquiv.smulOfNeZero ℝ (Fin n → ℝ) ((n : ℝ) + 1)
    (ne_of_gt (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one))).toAffineEquiv.trans
    (AffineEquiv.constVAdd ℝ (Fin n → ℝ) (-1))

@[simp] lemma dilation_apply (n : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    dilation n x i = ((n : ℝ) + 1) * x i - 1 := by
  change -1 + ((n : ℝ) + 1) * x i = _
  rw [sub_eq_add_neg, add_comm]

@[simp] lemma dilation_symm_apply (n : ℕ) (y : Fin n → ℝ) (i : Fin n) :
    (dilation n).symm y i = (y i + 1) / ((n : ℝ) + 1) := by
  have h := congrFun ((dilation n).apply_symm_apply y) i
  rw [dilation_apply, sub_eq_iff_eq_add] at h
  rw [eq_div_iff (ne_of_gt (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one)), mul_comm]
  exact h

/-- The centered simplex in `Fin n → ℝ` is the image of the solid standard simplex
under `x ↦ (n + 1) x - 1` (coordinatewise). -/
def centeredSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  dilation n '' solidSimplex n

private lemma sum_dilation (n : ℕ) (x : Fin n → ℝ) :
    ∑ i, dilation n x i = ((n : ℝ) + 1) * (∑ i, x i) - n := by
  simp only [dilation_apply, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- The centered simplex is cut out by the coordinate bounds `-1 ≤ y i` and the sum bound
`∑ i, y i ≤ 1`. -/
lemma mem_centeredSimplex_iff {n : ℕ} {y : Fin n → ℝ} :
    y ∈ centeredSimplex n ↔ (∀ i, -1 ≤ y i) ∧ ∑ i, y i ≤ 1 := by
  have ha : 0 < (n : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one
  have hsum (x : Fin n → ℝ) : ∑ i, dilation n x i ≤ 1 ↔ ∑ i, x i ≤ 1 := by
    rw [sum_dilation, sub_le_iff_le_add, add_comm (1 : ℝ)]
    simpa only [mul_one] using (mul_le_mul_iff_right₀ ha :
      ((n : ℝ) + 1) * (∑ i, x i) ≤ ((n : ℝ) + 1) * 1 ↔ ∑ i, x i ≤ 1)
  have hmem (x : Fin n → ℝ) :
      ((∀ i, -1 ≤ dilation n x i) ∧ ∑ i, dilation n x i ≤ 1) ↔ x ∈ solidSimplex n := by
    rw [mem_solidSimplex_iff, hsum]
    simp only [dilation_apply, le_sub_iff_add_le, neg_add_cancel, mul_nonneg_iff_of_pos_left ha]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (hmem x).2 hx
  · intro hy
    have h := (dilation n).apply_symm_apply y
    exact ⟨(dilation n).symm y, (hmem _).1 (h.symm ▸ hy), h⟩

/-- In dimension zero the centered simplex is the singleton consisting of the zero vector. -/
@[simp] lemma centeredSimplex_zero : centeredSimplex 0 = {0} := by
  ext x
  have hx : x = 0 := Subsingleton.elim _ _
  subst x
  simp [mem_centeredSimplex_iff]

/-- The centered simplex is convex. -/
lemma convex_centeredSimplex (n : ℕ) : Convex ℝ (centeredSimplex n) := by
  have hsum : IsLinearMap ℝ (fun x : Fin n → ℝ ↦ ∑ i, x i) := by
    constructor
    · intro x y
      simp only [Pi.add_apply, Finset.sum_add_distrib]
    · intro r x
      simp only [Pi.smul_apply, Finset.smul_sum]
  have hcoords : Convex ℝ (Ici (0 : Fin n → ℝ)) := by
    rw [← pi_univ_Ici]
    exact convex_pi fun _ _ ↦ convex_Ici _
  have h : Convex ℝ (solidSimplex n) := hcoords.inter (convex_halfSpace_le hsum 1)
  exact h.affine_image (dilation n : (Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ))

private lemma continuous_coordSum (n : ℕ) : Continuous (fun x : Fin n → ℝ ↦ ∑ i, x i) :=
  continuous_finsetSum _ fun i _ ↦ continuous_apply i

/-- The centered simplex is compact: the solid simplex is a closed subset of the unit cube,
and the dilation is continuous. -/
lemma isCompact_centeredSimplex (n : ℕ) : IsCompact (centeredSimplex n) := by
  have hclosed : IsClosed (solidSimplex n) :=
    isClosed_Ici.inter (isClosed_le (continuous_coordSum n) continuous_const)
  have hcompact : IsCompact (solidSimplex n) := by
    refine (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).of_isClosed_subset hclosed ?_
    intro x hx
    obtain ⟨hnonneg, hsum⟩ := mem_solidSimplex_iff.mp hx
    exact ⟨hnonneg, fun i ↦ (Finset.single_le_sum (fun j _ ↦ hnonneg j)
      (Finset.mem_univ i)).trans hsum⟩
  refine hcompact.image (continuous_pi fun i ↦ ?_)
  simp only [dilation_apply]
  exact (continuous_const.mul (continuous_apply i)).sub continuous_const

/-- Strict coordinate and sum bounds place a point in the interior of the centered simplex. -/
lemma mem_interior_centeredSimplex_of_lt {n : ℕ} {x : Fin n → ℝ}
    (hcoord : ∀ i, -1 < x i) (hsum : ∑ i, x i < 1) : x ∈ interior (centeredSimplex n) := by
  let U : Set (Fin n → ℝ) := (univ.pi fun _ ↦ Ioi (-1 : ℝ)) ∩ {y | ∑ i, y i < 1}
  have hopen : IsOpen U :=
    (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioi).inter
      (isOpen_lt (continuous_coordSum n) continuous_const)
  have hsub : U ⊆ centeredSimplex n := by
    intro y hy
    exact mem_centeredSimplex_iff.mpr ⟨fun i ↦ (hy.1 i (mem_univ i)).le, hy.2.le⟩
  exact interior_maximal hsub hopen ⟨fun i _ ↦ hcoord i, hsum⟩

/-- The origin lies in the interior of the centered simplex, also in dimension zero. -/
lemma zero_mem_interior_centeredSimplex (n : ℕ) : (0 : Fin n → ℝ) ∈ interior (centeredSimplex n) :=
  mem_interior_centeredSimplex_of_lt (by simp) (by simp)

/-- The centered simplex has nonempty interior in its ambient space. -/
lemma interior_centeredSimplex_nonempty (n : ℕ) : (interior (centeredSimplex n)).Nonempty :=
  ⟨0, zero_mem_interior_centeredSimplex n⟩

end

end MathlibExt.Geometry.CenteredSimplex
