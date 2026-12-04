/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.FixedPoint.Brouwer
public import MathlibExt.Analysis.Convex.BrouwerFixedPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.DenselyOrdered

/-!
Worked cases and boundary witnesses for Brouwer's theorem on the closed Euclidean unit ball,
`MathlibExt.Topology.FixedPoint.BrouwerWanted.brouwer_fixedPoint_closedBall` (Papadimitriou,
*Algorithmic Game Theory*, Chapter 2, §2.2.1), and for the general form
`MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint`.

* `halfNeg_two_fixedPoint`: the unit-ball theorem applied to `x ↦ -(1/2) • x` on the closed unit
  ball of `ℝ²`; independently, `halfNeg_fixedPoint_eq_zero` shows `0` is its only fixed point.
* `dimZero_fixedPoint`, `dimZero_every_point_fixed`: dimension zero, where the ball is a point.
* `affine_interval_fixedPoint`: the general theorem applied to the affine map `x ↦ (x + 1) / 3` on
  `[0, 1]`, whose only fixed point is computed independently to be `1/2`
  (`affine_interval_fixed_iff`).
* `halveIoo_boundary`: `x ↦ x / 2` is a continuous self-map of the convex, nonempty, noncompact
  open interval `(0, 1)` with no fixed point.
* `swapPair_boundary`: `x ↦ 1 - x` is a continuous self-map of the compact, nonempty, nonconvex
  pair `{0, 1}` with no fixed point.
-/

@[expose] public section

open Metric MathlibExt.Topology.FixedPoint.BrouwerWanted

namespace MathlibExtTest.Topology.FixedPoint.Brouwer

/-- The closed unit ball of `EuclideanSpace ℝ (Fin n)`. -/
noncomputable abbrev Ball (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := closedBall 0 1

/-- The contraction `x ↦ -(1/2) • x` of the closed unit ball. -/
noncomputable def halfNeg (n : ℕ) : Ball n → Ball n := fun x =>
  ⟨-((1 / 2 : ℝ) • (x : EuclideanSpace ℝ (Fin n))), by
    have hx := mem_closedBall_zero_iff.mp x.2
    rw [mem_closedBall_zero_iff, norm_neg, norm_smul]
    have h2 : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
    rw [h2]
    linarith [norm_nonneg (x : EuclideanSpace ℝ (Fin n))]⟩

theorem continuous_halfNeg (n : ℕ) : Continuous (halfNeg n) :=
  (by fun_prop : Continuous fun x : Ball n =>
    -((1 / 2 : ℝ) • (x : EuclideanSpace ℝ (Fin n)))).subtype_mk _

/-- Independent computation: the only fixed point of `halfNeg n` is the center. -/
theorem halfNeg_fixedPoint_eq_zero {n : ℕ} (x : Ball n) (hx : halfNeg n x = x) :
    (x : EuclideanSpace ℝ (Fin n)) = 0 := by
  have h : -((1 / 2 : ℝ) • (x : EuclideanSpace ℝ (Fin n))) = x := congrArg Subtype.val hx
  have hn : ‖(x : EuclideanSpace ℝ (Fin n))‖ = 1 / 2 * ‖(x : EuclideanSpace ℝ (Fin n))‖ := by
    conv_lhs => rw [← h]
    rw [norm_neg, norm_smul]
    norm_num
  exact norm_eq_zero.mp (by linarith)

/-- Worked case in dimension two: the closed-unit-ball theorem yields a fixed point of `halfNeg`,
and it is the center. -/
theorem halfNeg_two_fixedPoint :
    ∃ x : Ball 2, halfNeg 2 x = x ∧ (x : EuclideanSpace ℝ (Fin 2)) = 0 := by
  obtain ⟨x, hx⟩ := brouwer_fixedPoint_closedBall (halfNeg 2) (continuous_halfNeg 2)
  exact ⟨x, hx, halfNeg_fixedPoint_eq_zero x hx⟩

/-- Dimension zero is covered by the closed-unit-ball theorem. -/
theorem dimZero_fixedPoint (f : Ball 0 → Ball 0) (hf : Continuous f) : ∃ x, f x = x :=
  brouwer_fixedPoint_closedBall f hf

/-- Independent check in dimension zero: the ball is a single point, so every point of every
self-map is fixed. -/
theorem dimZero_every_point_fixed (f : Ball 0 → Ball 0) (x : Ball 0) : f x = x :=
  Subtype.ext (PiLp.ext fun i => Fin.elim0 i)

/-- Independent computation: on `[0, 1]`, the affine map `x ↦ (x + 1) / 3` fixes exactly
`1/2`. -/
theorem affine_interval_fixed_iff (x : ℝ) : (x + 1) / 3 = x ↔ x = 1 / 2 := by
  constructor
  · intro h
    linarith
  · rintro rfl
    norm_num

/-- Worked case: the general Brouwer theorem yields a fixed point of `x ↦ (x + 1) / 3` on
`[0, 1]`, and it is `1/2`. -/
theorem affine_interval_fixedPoint : ∃ x ∈ Set.Icc (0 : ℝ) 1, (x + 1) / 3 = x ∧ x = 1 / 2 := by
  obtain ⟨x, hx, hfix⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
    isCompact_Icc (convex_Icc 0 1) ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
    (f := fun x : ℝ => (x + 1) / 3)
    ((continuous_id.add continuous_const).div_const 3).continuousOn
    (fun x hx => Set.mem_Icc.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  exact ⟨x, hx, hfix, (affine_interval_fixed_iff x).mp hfix⟩

/-- The halving map on the open interval `(0, 1)`. -/
noncomputable def halveIoo : Set.Ioo (0 : ℝ) 1 → Set.Ioo (0 : ℝ) 1 := fun x =>
  ⟨(x : ℝ) / 2, Set.mem_Ioo.mpr ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩

theorem continuous_halveIoo : Continuous halveIoo :=
  (continuous_subtype_val.div_const 2).subtype_mk _

theorem halveIoo_no_fixedPoint (x : Set.Ioo (0 : ℝ) 1) : halveIoo x ≠ x := by
  intro h
  have h' : (x : ℝ) / 2 = x := congrArg Subtype.val h
  linarith [x.2.1]

theorem not_isCompact_Ioo : ¬ IsCompact (Set.Ioo (0 : ℝ) 1) := by
  intro h
  have h0 : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact Set.left_mem_Icc.mpr zero_le_one
  rw [h.isClosed.closure_eq] at h0
  exact lt_irrefl 0 h0.1

/-- Boundary witness for compactness: on the convex nonempty noncompact interval `(0, 1)`, the
continuous halving map has no fixed point. -/
theorem halveIoo_boundary :
    Convex ℝ (Set.Ioo (0 : ℝ) 1) ∧ (Set.Ioo (0 : ℝ) 1).Nonempty ∧
      ¬ IsCompact (Set.Ioo (0 : ℝ) 1) ∧ Continuous halveIoo ∧ ∀ x, halveIoo x ≠ x :=
  ⟨convex_Ioo 0 1, ⟨1 / 2, by norm_num⟩, not_isCompact_Ioo, continuous_halveIoo,
    halveIoo_no_fixedPoint⟩

/-- The swap `x ↦ 1 - x` of the two-point set `{0, 1}`. -/
noncomputable def swapPair : ({0, 1} : Set ℝ) → ({0, 1} : Set ℝ) := fun x =>
  ⟨1 - (x : ℝ), by
    have hx := x.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with h | h <;> rw [h] <;> norm_num⟩

theorem continuous_swapPair : Continuous swapPair :=
  (continuous_const.sub continuous_subtype_val).subtype_mk _

theorem swapPair_no_fixedPoint (x : ({0, 1} : Set ℝ)) : swapPair x ≠ x := by
  intro h
  have h' : 1 - (x : ℝ) = x := congrArg Subtype.val h
  have hx := x.2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with h0 | h1
  · rw [h0] at h'
    norm_num at h'
  · rw [h1] at h'
    norm_num at h'

theorem not_convex_pair : ¬ Convex ℝ ({0, 1} : Set ℝ) := by
  intro h
  have hmid := h (by simp : (0 : ℝ) ∈ ({0, 1} : Set ℝ)) (by simp : (1 : ℝ) ∈ ({0, 1} : Set ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul, Set.mem_insert_iff, Set.mem_singleton_iff] at hmid
  norm_num at hmid

/-- Boundary witness for convexity: on the compact nonempty nonconvex pair `{0, 1}`, the
continuous swap has no fixed point. -/
theorem swapPair_boundary :
    IsCompact ({0, 1} : Set ℝ) ∧ ({0, 1} : Set ℝ).Nonempty ∧ ¬ Convex ℝ ({0, 1} : Set ℝ) ∧
      Continuous swapPair ∧ ∀ x, swapPair x ≠ x :=
  ⟨(Set.toFinite _).isCompact, ⟨0, by simp⟩, not_convex_pair, continuous_swapPair,
    swapPair_no_fixedPoint⟩

end MathlibExtTest.Topology.FixedPoint.Brouwer
