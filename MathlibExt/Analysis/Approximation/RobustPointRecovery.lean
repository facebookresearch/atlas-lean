/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Linarith

/-!
# Point recovery from unreliable Lipschitz samples

A report need only be accurate on one unknown member of a family of reliable sets. Two
possible explanations of the same report share the constraints on the intersection of
their reliable sets. Conversely, opposite truncated distance cones can give the same
report when the intersection contains no sufficiently informative observation.
-/

public section

open Set

namespace MathlibExt.Analysis.Approximation

/-- For real 1-Lipschitz functions on a pseudometric space, let each sample have a nonnegative
error allowance `e i`. A report is accurate within those allowances on some unknown set in
`good`, and unrestricted elsewhere. A single estimator from reports can recover the value at
`x` within `R ≥ 0` for every such function and report if and only if every two sets in `good`
share, for every `δ > 0`, a sample whose distance to `x` plus its allowance is less than
`R + δ`. The sample family need not be finite and the threshold need not be attained. -/
theorem exists_robust_point_estimator_iff {X I : Type*} [PseudoMetricSpace X]
    (site : I → X) (x : X) (e : I → ℝ) (he : ∀ i, 0 ≤ e i) (good : Set (Set I))
    {R : ℝ} (hR : 0 ≤ R) :
    (∃ E : (I → ℝ) → ℝ, ∀ (y : I → ℝ) (f : X → ℝ), LipschitzWith 1 f →
      (∃ A ∈ good, ∀ i ∈ A, |f (site i) - y i| ≤ e i) → |E y - f x| ≤ R) ↔
    ∀ A ∈ good, ∀ B ∈ good, ∀ δ : ℝ, 0 < δ →
      ∃ i ∈ A ∩ B, dist (site i) x + e i < R + δ := by
  classical
  constructor
  · rintro ⟨E, hE⟩ A hA B hB δ hδ
    by_contra h
    let F (z : X) := max 0 (R + δ - dist z x)
    have pos (z : X) : 0 ≤ F z := le_max_left _ _
    have diff (z w : X) : F z - F w ≤ dist z w := by
      apply sub_le_iff_le_add.mpr
      apply max_le (add_nonneg dist_nonneg (pos w))
      have low : R + δ - dist w x ≤ F w := le_max_right _ _
      linarith [dist_triangle w z x, dist_comm w z]
    have lip : LipschitzWith 1 F := by
      apply LipschitzWith.of_dist_le_mul
      intro z w
      rw [Real.dist_eq, NNReal.coe_one, one_mul]
      exact abs_le.mpr ⟨by linarith [diff w z, dist_comm z w], diff z w⟩
    have neg : LipschitzWith 1 (fun z => -F z) := by
      apply LipschitzWith.of_dist_le_mul
      intro z w
      rw [Real.dist_eq, show -F z - -F w = -(F z - F w) by linarith, abs_neg, ← Real.dist_eq]
      exact lip.dist_le_mul z w
    have shared (i : I) (hi : i ∈ A ∩ B) : F (site i) ≤ e i := by
      apply max_le (he i)
      have hle := le_of_not_gt (fun hlt => h ⟨i, hi, hlt⟩ : ¬ dist (site i) x + e i < R + δ)
      linarith
    let y (i : I) := if i ∈ A then if i ∈ B then 0 else F (site i) else -F (site i)
    have h₁ := hE y F lip ⟨A, hA, by
      intro i hi
      by_cases hj : i ∈ B
      · simpa [y, hi, hj, abs_of_nonneg (pos (site i))] using shared i ⟨hi, hj⟩
      · simpa [y, hi, hj] using he i⟩
    have h₂ := hE y (fun z => -F z) neg ⟨B, hB, by
      intro i hi
      by_cases hj : i ∈ A
      · simpa [y, hi, hj, abs_of_nonneg (pos (site i))] using shared i ⟨hj, hi⟩
      · simpa [y, hj] using he i⟩
    have hx : F x = R + δ := by simp [F, max_eq_right (add_nonneg hR hδ.le)]
    linarith [(abs_le.mp h₁).1, (abs_le.mp h₂).2]
  · intro overlap
    let S (y : I → ℝ) := {v : ℝ | ∃ f : X → ℝ, LipschitzWith 1 f ∧
      (∃ A ∈ good, ∀ i ∈ A, |f (site i) - y i| ≤ e i) ∧ v = f x}
    have spread (y : I → ℝ) (v w : ℝ) (hv : v ∈ S y) (hw : w ∈ S y) : v ≤ w + 2 * R := by
      obtain ⟨f, hf, ⟨A, hA, ha⟩, rfl⟩ := hv
      obtain ⟨g, hg, ⟨B, hB, hb⟩, rfl⟩ := hw
      apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨i, ⟨hi, hj⟩, hcost⟩ := overlap A hA B hB (ε / 2) (half_pos hε)
      have bound (p : X → ℝ) (hp : LipschitzWith 1 p) :
          |p (site i) - p x| ≤ dist (site i) x := by
        simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using hp.dist_le_mul (site i) x
      linarith [(abs_le.mp (bound f hf)).1, (abs_le.mp (bound g hg)).2,
        (abs_le.mp (ha i hi)).2, (abs_le.mp (hb i hj)).1]
    refine ⟨fun y => sSup (S y) - R, ?_⟩
    intro y f hf ha
    have hv : f x ∈ S y := ⟨f, hf, ha, rfl⟩
    have upper : f x + 2 * R ∈ upperBounds (S y) := fun v h => spread y v (f x) h hv
    have hlo := le_csSup ⟨_, upper⟩ hv
    have hhi := csSup_le ⟨_, hv⟩ upper
    exact abs_le.mpr ⟨by linarith, by linarith⟩

end MathlibExt.Analysis.Approximation
