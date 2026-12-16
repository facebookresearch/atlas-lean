/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Variational.EkelandCaristi
import Mathlib.Tactic.Linarith

/-!
# Lifting a target through a closed relation

Two potentials on the second coordinate pay separately for horizontal and vertical motion.
Their sum controls the product metric for Caristi's theorem, but keeping both initial
budgets in the domain preserves the sharper horizontal bound.
-/

public section

open Set

namespace MathlibExt.Analysis.Variational

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y]

/-- Let `G` be a closed relation between complete metric spaces, with `(x₀, y₀) ∈ G`.
Let `P` and `Q` be lower semicontinuous real functions on the second space with sum bounded
below. Consider only pairs reachable within the two initial budgets: the coordinate distances
from `(x₀, y₀)` are bounded by the respective drops in `P` and `Q`. If each such pair in `G`
off the target fiber can move to a different pair in `G` with both distances paid by the
corresponding potential drops, then the fiber contains a pair within both initial budgets. -/
theorem exists_lift_of_two_potentials {G : Set (X × Y)} (hG : IsClosed G)
    {x₀ : X} {y₀ : Y} (h₀ : (x₀, y₀) ∈ G) (z : Y) (P Q : Y → ℝ)
    (hP : LowerSemicontinuous P) (hQ : LowerSemicontinuous Q)
    (hb : BddBelow (range fun y => P y + Q y))
    (step : ∀ p ∈ G, dist x₀ p.1 + P p.2 ≤ P y₀ → dist y₀ p.2 + Q p.2 ≤ Q y₀ →
      p.2 ≠ z → ∃ q ∈ G, q ≠ p ∧ dist p.1 q.1 ≤ P p.2 - P q.2 ∧
        dist p.2 q.2 ≤ Q p.2 - Q q.2) :
    ∃ x, (x, z) ∈ G ∧ dist x₀ x ≤ P y₀ - P z ∧ dist y₀ z ≤ Q y₀ - Q z := by
  let S := G ∩ {p : X × Y | dist x₀ p.1 + P p.2 ≤ P y₀} ∩
    {p : X × Y | dist y₀ p.2 + Q p.2 ≤ Q y₀}
  have hS : IsClosed S := by
    have hx : Continuous (fun p : X × Y => dist x₀ p.1) := continuous_const.dist continuous_fst
    have hy : Continuous (fun p : X × Y => dist y₀ p.2) := continuous_const.dist continuous_snd
    have h₁ := hx.lowerSemicontinuous.add (hP.comp continuous_snd)
    have h₂ := hy.lowerSemicontinuous.add (hQ.comp continuous_snd)
    exact (hG.inter (h₁.isClosed_preimage _)).inter (h₂.isClosed_preimage _)
  let : CompleteSpace S := hS.isComplete.completeSpace_coe
  let : Nonempty S := ⟨⟨(x₀, y₀), ⟨⟨h₀, by simp⟩, by simp⟩⟩⟩
  let φ : S → ℝ := fun p => P p.val.2 + Q p.val.2
  have hφ : LowerSemicontinuous φ :=
    (hP.add hQ).comp (continuous_snd.comp continuous_subtype_val)
  have hbound : BddBelow (range φ) := by
    obtain ⟨b, h⟩ := hb
    refine ⟨b, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact h (mem_range_self p.val.2)
  by_contra hmiss
  have move (p : S) : ∃ q : S, q ≠ p ∧ dist p q ≤ φ p - φ q := by
    have hx : dist x₀ p.val.1 + P p.val.2 ≤ P y₀ := p.property.1.2
    have hy : dist y₀ p.val.2 + Q p.val.2 ≤ Q y₀ := p.property.2
    have hne : p.val.2 ≠ z := by
      intro he
      apply hmiss
      rw [← he]
      exact ⟨p.val.1, p.property.1.1, le_sub_iff_add_le.mpr hx, le_sub_iff_add_le.mpr hy⟩
    obtain ⟨q, hq, hqp, ha, hd⟩ := step p.val p.property.1.1 hx hy hne
    have hqS : q ∈ S := by
      refine ⟨⟨hq, ?_⟩, ?_⟩
      · change dist x₀ q.1 + P q.2 ≤ P y₀
        linarith [dist_triangle x₀ p.val.1 q.1]
      · change dist y₀ q.2 + Q q.2 ≤ Q y₀
        linarith [dist_triangle y₀ p.val.2 q.2]
    refine ⟨⟨q, hqS⟩, fun h => hqp (congrArg Subtype.val h), ?_⟩
    change dist p.val q ≤ P p.val.2 + Q p.val.2 - (P q.2 + Q q.2)
    rw [Prod.dist_eq]
    exact max_le (by linarith [dist_nonneg (x := p.val.2) (y := q.2)])
      (by linarith [dist_nonneg (x := p.val.1) (y := q.1)])
  choose T hne hcost using move
  obtain ⟨p, hp⟩ := MetaMathlibExt.caristi_fixedPoint hφ hbound hcost
  exact hne p hp

/-- For a closed relation between complete metric spaces, suppose an off-target pair can
strictly reduce its distance to `z`, paying for horizontal and vertical travel by `A` and `B`
times the residual decrease, respectively, with nonnegative `A` and `B`. It suffices to have
these corrections within the two initial budgets. Then there is an exact lift within `A`
times the initial residual, without any uniform fractional decrease assumption. -/
theorem exists_lift_of_residual_descent {G : Set (X × Y)} (hG : IsClosed G)
    {x₀ : X} {y₀ : Y} (h₀ : (x₀, y₀) ∈ G) (z : Y) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (step : ∀ p ∈ G, dist x₀ p.1 + A * dist p.2 z ≤ A * dist y₀ z →
      dist y₀ p.2 + B * dist p.2 z ≤ B * dist y₀ z → p.2 ≠ z →
      ∃ q ∈ G, dist q.2 z < dist p.2 z ∧ dist p.1 q.1 ≤ A * (dist p.2 z - dist q.2 z) ∧
        dist p.2 q.2 ≤ B * (dist p.2 z - dist q.2 z)) :
    ∃ x, (x, z) ∈ G ∧ dist x₀ x ≤ A * dist y₀ z := by
  have hc : Continuous (fun y => dist y z) := continuous_id.dist continuous_const
  obtain ⟨x, hx, hdist, _⟩ := exists_lift_of_two_potentials hG h₀ z
    (fun y => A * dist y z) (fun y => B * dist y z)
    (hc.const_mul A).lowerSemicontinuous (hc.const_mul B).lowerSemicontinuous
    (by
      refine ⟨0, ?_⟩
      rintro _ ⟨y, rfl⟩
      exact add_nonneg (mul_nonneg hA dist_nonneg) (mul_nonneg hB dist_nonneg))
    (by
      intro p hp hx hy hne
      obtain ⟨q, hq, hlt, hd, he⟩ := step p hp hx hy hne
      refine ⟨q, hq, ?_, by simpa only [mul_sub] using hd, by simpa only [mul_sub] using he⟩
      rintro rfl
      exact lt_irrefl _ hlt)
  exact ⟨x, hx, by simpa using hdist⟩

end MathlibExt.Analysis.Variational
