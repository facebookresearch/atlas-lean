/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.TwoPointProfileExtensions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Two-point metrics, attainable endpoints and profiles on incomplete spaces -/

open Metric Set

namespace TwoPointProfileExtensionsTest

@[instance_reducible] private def onBool (r : ℝ) (hr : 0 < r) : MetricSpace Bool :=
  MetricSpace.induced (fun i : Bool ↦ if i then r else 0)
    (by intro i j h; cases i <;> cases j <;> simp_all [hr.ne',hr.ne]) inferInstance

-- Jiří Lebl, Basic Analysis I, v6.3, §7.1, Exercise 7.1.3, printed p. 261,
-- https://www.jirka.org/ra/. Pull back the real metric along two embeddings of the same labels.
example : ∃ m₁ m₂ : MetricSpace Bool,
    m₁ ≠ m₂ ∧ m₁.dist false true = 1 ∧ m₂.dist false true = 2 := by
  refine ⟨onBool 1 (by norm_num),onBool 2 (by norm_num),?_,?_,?_⟩
  · intro h
    have hh := congrArg (fun m : MetricSpace Bool ↦ m.dist false true) h
    change |(0:ℝ)-1| = |(0:ℝ)-2| at hh; norm_num at hh
  · change |(0:ℝ)-1| = 1; norm_num
  · change |(0:ℝ)-2| = 2; norm_num

private lemma unitProfile (r : ℝ) (hr : 0 ≤ r) : IsExtensionProfile (fun _ : Unit ↦ r) := by
  intro x y; cases x; cases y; simp [add_nonneg hr hr]

-- The lower endpoint and the upper endpoint can differ: every distance in [3,7]
-- is realizable, and values on either side are ruled out.
example : twoPointExtensionDistances (fun _ : Unit ↦ (2:ℝ)) (fun _ ↦ 5) = Icc 3 7 := by
  rw [(twoPointExtensionDistances_eq_Icc (unitProfile 2 (by norm_num))
    (unitProfile 5 (by norm_num))).1]; norm_num

-- On the same base, insist that the new labels are genuinely different. Here the full
-- closed interval survives because even its lower endpoint is positive.
example (r : ℝ) : (∃ m : MetricSpace (Unit ⊕ Bool), (∀ x y, m.dist (.inl x) (.inl y) = dist x y) ∧
    (∀ x, m.dist (.inl x) (.inr false) = 2 ∧ m.dist (.inl x) (.inr true) = 5) ∧
      m.dist (.inr false) (.inr true) = r) ↔ r ∈ Icc 3 7 := by
  rw [exists_metric_twoPoint_extension_iff (unitProfile 2 (by norm_num))
    (unitProfile 5 (by norm_num))]; norm_num [mem_Icc]; intro h₁ _; linarith

-- Two equal positive profiles permit zero distance for pseudometrics but not for metrics.
example : 0 ∈ twoPointExtensionDistances (fun _ : Unit ↦ (1:ℝ)) (fun _ ↦ 1) ∧
    ¬ ∃ m : MetricSpace (Unit ⊕ Bool), (∀ x y, m.dist (.inl x) (.inl y) = dist x y) ∧
      (∀ x, m.dist (.inl x) (.inr false) = 1 ∧ m.dist (.inl x) (.inr true) = 1) ∧
      m.dist (.inr false) (.inr true) = 0 := by
  have h := unitProfile 1 (by norm_num)
  rw [(twoPointExtensionDistances_eq_Icc h h).1,exists_metric_twoPoint_extension_iff h h]
  norm_num

-- A positive uniform lower bound precludes rigidity, not existence: every admissible second
-- profile has at least one realization, but not all second profiles have a unique separation.
example {X : Type*} [PseudoMetricSpace X] [Nonempty X] {p : X → ℝ} (hp : IsExtensionProfile p)
    {c : ℝ} (hc : 0 < c) (hl : ∀ x, c ≤ p x) :
    (∀ q, IsExtensionProfile q → (twoPointExtensionDistances p q).Nonempty) ∧
      ¬ (∀ q, IsExtensionProfile q → (twoPointExtensionDistances p q).Subsingleton) := by
  refine ⟨fun q hq ↦ (twoPointExtensionDistances_eq_Icc hp hq).2, fun h ↦ ?_⟩
  have zero := (unique_extension_distances_iff hp).mp h
  exact hc.not_ge (zero ▸ le_ciInf hl)

private abbrev Ray := Set.Ioi (0 : ℝ)
private def missing (x : Ray) : ℝ := x.val
private lemma missing_profile : IsExtensionProfile missing := by
  intro x y; change |x.val-y.val| ≤ |x.val-y.val| ∧ |x.val-y.val| ≤ x.val+y.val
  have hx : 0 < x.val := x.property
  have hy : 0 < y.val := y.property
  exact ⟨le_rfl,abs_le.mpr ⟨by linarith,by linarith⟩⟩

-- On the open positive ray, distance to the missing origin forces a unique distance
-- against every other profile, but distance to no old point has that profile.
example : (∀ q, IsExtensionProfile q → (twoPointExtensionDistances missing q).Subsingleton) ∧
    ¬ ∃ a, ∀ x, missing x = dist x a := by
  constructor
  · apply (unique_extension_distances_iff missing_profile).mpr; apply le_antisymm
    · apply le_of_forall_pos_le_add; intro ε hε
      have hb : BddBelow (range missing) := ⟨0,fun _ ⟨x,e⟩ ↦ e ▸ x.property.le⟩
      rw [zero_add]; exact ciInf_le hb (⟨ε,hε⟩ : Ray)
    · exact le_ciInf fun x ↦ x.property.le
  · rintro ⟨a,ha⟩; exact a.property.ne' ((ha a).trans (dist_self a))

-- The positive ray also permits a genuine metric with two new labels at distance one.
-- Their distance profiles are x and x+1: each triangle through the base gives a strict
-- upper bound 2x+1, yet the infimum of these bounds is one.
example : (∃ m : MetricSpace (Ray ⊕ Bool), (∀ x y, m.dist (.inl x) (.inl y) = dist x y) ∧
    (∀ x, m.dist (.inl x) (.inr false) = missing x ∧ m.dist (.inl x) (.inr true) = missing x+1) ∧
    m.dist (.inr false) (.inr true) = 1) ∧
    (⨅ x, missing x + (missing x + 1)) = 1 ∧ ∀ x, 1 < missing x + (missing x + 1) := by
  have hx (x : Ray) : 0 < missing x := x.property
  have hlo (x : Ray) : |missing x - (missing x+1)| = 1 := by rw [sub_add_cancel_left]; norm_num
  have hq : IsExtensionProfile (fun x ↦ missing x + 1) := by
    intro x y; rw [add_sub_add_right_eq_sub]
    exact ⟨(missing_profile x y).1,by linarith only [(missing_profile x y).2]⟩
  have hi : (⨅ x, missing x + (missing x + 1)) = 1 := by
    have lb (x : Ray) : 1 ≤ missing x + (missing x+1) := by linarith [hx x]
    apply le_antisymm _ (le_ciInf lb); apply le_of_forall_pos_le_add; intro ε hε
    have hb : BddBelow (range (fun x ↦ missing x + (missing x + 1))) := by
      refine ⟨1,?_⟩; rintro _ ⟨x,rfl⟩; exact lb x
    have h := ciInf_le hb (⟨ε/2,half_pos hε⟩ : Ray)
    change (⨅ x, missing x + (missing x + 1)) ≤ ε/2 + (ε/2+1) at h; linarith
  refine ⟨(exists_metric_twoPoint_extension_iff missing_profile hq 1).mpr ?_,hi,fun x ↦ ?_⟩
  · refine ⟨fun x ↦ ⟨hx x,by linarith [hx x]⟩,one_pos,?_⟩
    simp only [hlo,ciSup_const,hi,mem_Icc,le_refl,and_self]
  · linarith [hx x]

private lemma oldProfile (a : ℝ) : IsExtensionProfile (fun x ↦ dist x a) :=
  fun x y ↦ ⟨abs_dist_sub_le x y a,dist_triangle_right x y a⟩

-- In a complete base a known point gives rigidity. Conversely, every profile that
-- forces all separations, even when X is unbounded as here, must be represented.
example (a : ℝ) : ∀ q, IsExtensionProfile q →
    (twoPointExtensionDistances (fun x ↦ dist x a) q).Subsingleton :=
  (unique_extension_distances_iff_represented (oldProfile a)).mpr ⟨a,fun _ ↦ rfl⟩

example {p : ℝ → ℝ} (hp : IsExtensionProfile p)
    (h : ∀ q, IsExtensionProfile q → (twoPointExtensionDistances p q).Subsingleton) :
    ∃ a, p a = 0 := by
  obtain ⟨a,ha⟩ := (unique_extension_distances_iff_represented hp).mp h
  exact ⟨a,(ha a).trans (dist_self a)⟩

end TwoPointProfileExtensionsTest
