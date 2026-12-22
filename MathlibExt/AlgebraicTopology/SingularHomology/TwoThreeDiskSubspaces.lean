/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.TwoThreeDiskHomology
import Mathlib.Tactic

/-! # Selected disks and the topology of their subspaces -/

public noncomputable section
open Set Function Metric Topology
open DiskFamily DiskFamily.Glued
namespace TwoThreeDisks.Attaching
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "S" => sphere (0 : V) 1
local notation "D" => closedBall (0 : V) 1
local notation "B" => ball (0 : V) 1
variable (a : Attaching) (t : Selection)
local notation "Full" => Glued (a.family Selection.both)

@[expose]
def allSlot (i : Bool) : Selection.both.Slot := ⟨i, rfl⟩

private def includeFun : Glued (a.family t) → Full
  | .base y => .base y
  | .inside j z => .inside (allSlot j.val) z

private lemma include_param (j : t.Slot) (z : D) : a.includeFun t (param (a.family t) j z) =
    param (a.family .both) (allSlot j.val) z := by
  rcases param_cases (a.family t) j z with ⟨u, rfl⟩ | ⟨u, eq, hu⟩
  · rw [param_boundary, param_boundary]; rfl
  · have ez : z = ⟨u.val, ball_subset_closedBall u.prop⟩ := Subtype.ext eq.symm
    rw [hu, ez, param_inside]; rfl

def inclusion : C(Glued (a.family t), Full) := ⟨a.includeFun t,
  (Glued.continuous_iff _ _).mpr ⟨continuous_base _, fun j ↦ by
    change Continuous (fun z ↦ a.includeFun t (param (a.family t) j z))
    simpa only [include_param] using continuous_param (a.family .both) (allSlot j.val)⟩⟩

lemma inclusion_base (y : S) : a.inclusion t (.base y) = .base y := by rfl
lemma inclusion_inside (i : t.Slot) (z : B) :
    a.inclusion t (.inside i z) = .inside (allSlot i.val) z := by rfl
lemma inclusion_param (i : t.Slot) (z : D) : a.inclusion t (param (a.family t) i z) =
    param (a.family .both) (allSlot i.val) z := a.include_param t i z

private lemma include_inj : Injective (a.inclusion t) := by
  rintro (y | ⟨⟨i, hi⟩, v⟩) (z | ⟨⟨j, hj⟩, w⟩) eq
  · exact congrArg Glued.base (Glued.base.inj eq)
  · rw [inclusion_base, inclusion_inside] at eq; contradiction
  · rw [inclusion_base, inclusion_inside] at eq; contradiction
  · rw [inclusion_inside, inclusion_inside] at eq
    obtain ⟨h, e⟩ := Glued.inside.inj eq
    have : i = j := congrArg Subtype.val h; subst j; subst w; rfl

lemma isClosedEmbedding_inclusion : IsClosedEmbedding (a.inclusion t) := by
  apply IsClosedEmbedding.of_continuous_injective_isClosedMap
    (a.inclusion t).continuous (a.include_inj t)
  intro A ha
  obtain ⟨hb, hd⟩ := (closed_iff (a.family t) A).mp ha
  apply (closed_iff (a.family .both) _).mpr; constructor
  · convert hb using 1; ext y
    change (base y : Full) ∈ (a.inclusion t) '' A ↔ _
    rw [← inclusion_base a t y, (a.include_inj t).mem_set_image]; rfl
  · rintro ⟨j, _⟩; by_cases hj : t.keep j = true
    · convert hd ⟨j, hj⟩ using 1; ext z
      change param (a.family .both) (allSlot j) z ∈ (a.inclusion t) '' A ↔ _
      rw [← inclusion_param a t ⟨j, hj⟩, (a.include_inj t).mem_set_image]; rfl
    · let U : Set S := (a.attach j) ⁻¹' (Glued.base ⁻¹' A)
      have hu : IsClosed U := hb.preimage (a.attach j).continuous
      have hc := isClosed_sphere.isClosedEmbedding_subtypeVal.isClosedMap U hu
      let V' : Set D := Subtype.val ⁻¹' ((Subtype.val : S → V) '' U)
      have hV : IsClosed V' := hc.preimage continuous_subtype_val
      convert hV using 1; ext z
      change param (a.family .both) (allSlot j) z ∈ (a.inclusion t) '' A ↔ _
      rcases param_cases (a.family .both) (allSlot j) z with ⟨u, rfl⟩ | ⟨u, eq, he⟩
      · rw [param_boundary, ← inclusion_base a t, (a.include_inj t).mem_set_image]
        change _ ↔ u.val ∈ (Subtype.val : S → V) '' U
        rw [Subtype.val_injective.mem_set_image]; rfl
      · rw [he]; constructor
        · rintro ⟨(y | ⟨⟨k, hk⟩, v⟩), _, e⟩
          · rw [inclusion_base] at e; contradiction
          · rw [inclusion_inside] at e
            have same : k = j := congrArg Subtype.val (Glued.inside.inj e).1
            exact (hj (same ▸ hk)).elim
        · rintro ⟨w, _, hw⟩; have := mem_sphere_zero_iff_norm.mp w.prop
          have hu := mem_ball_zero_iff.mp u.prop; change w.val = z.val at hw; rw [hw, ← eq] at this
          exact (hu.ne this).elim

lemma range_base (y : S) : (base y : Full) ∈ range (a.inclusion t) := ⟨.base y, rfl⟩
lemma range_inside (j : Selection.both.Slot) (z : B) :
    (inside j z : Full) ∈ range (a.inclusion t) ↔ t.keep j.val = true := by
  constructor
  · rintro ⟨(y | ⟨k, u⟩), e⟩
    · rw [inclusion_base] at e; contradiction
    · rw [inclusion_inside] at e
      exact (congrArg Subtype.val (Glued.inside.inj e).1) ▸ k.prop
  · intro h; exact ⟨.inside ⟨j.val, h⟩ z, rfl⟩

end TwoThreeDisks.Attaching
