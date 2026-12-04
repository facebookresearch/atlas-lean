/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.FixedPoint.Brouwer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Worked cases for Brouwer's theorem on the closed Euclidean unit ball,
`MathlibExt.Topology.FixedPoint.BrouwerWanted.brouwer_fixedPoint_closedBall` (Papadimitriou,
*Algorithmic Game Theory*, Chapter 2, §2.2.1, p. 32).

* `halfNeg_two_fixedPoint`: the unit-ball theorem applied to `x ↦ -(1/2) • x` on the closed unit
  ball of `ℝ²`; independently, `halfNeg_fixedPoint_eq_zero` shows `0` is its only fixed point.
* `dimZero_fixedPoint`, `dimZero_every_point_fixed`: dimension zero, where the ball is a point.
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

end MathlibExtTest.Topology.FixedPoint.Brouwer
