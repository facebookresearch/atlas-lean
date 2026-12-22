/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Homotopy.RelativeCovering
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Tactic

/-! On the circle the free endpoint may lift to a different sheet from the terminal mark. -/

noncomputable section
open RelativeCovering ContinuousMap Set
open scoped unitInterval Topology
namespace RelativeCoveringTest

private def wrap : C(ℝ, UnitAddCircle) := ⟨(↑), AddCircle.continuous_mk' 1⟩
private theorem cover : IsCoveringMap wrap := AddCircle.isCoveringMap_coe 1

private def backward (m : ℤ) : C(I, ℝ) := ⟨fun t ↦ m * ((t : ℝ) - 1), by fun_prop⟩

private def up (m : ℤ) : {f : C(I, ℝ) // f 0 ∈ wrap ⁻¹' {0} ∧ f 1 = 0} :=
  ⟨backward m, by
    change ((m * ((0 : I).val - 1) : ℝ) : UnitAddCircle) = 0
    rw [AddCircle.coe_eq_zero_iff]; exact ⟨-m, by simp⟩,
    by simp [backward]⟩

-- Give the inverse the *actual projected path*, not an existential lift. Reading
-- its free endpoint recovers minus the winding count for any number of turns.
example (m : ℤ) : let q : {f : C(I, UnitAddCircle) // f 0 ∈ ({0} : Set UnitAddCircle) ∧
      f 1 = wrap 0} := ⟨wrap.comp (backward m), (up m).property.1, congrArg wrap (up m).property.2⟩
    ((paths cover {0} 0).symm q).val 0 = -(m : ℝ) := by
  intro q
  have h : paths cover {0} 0 (up m) = q := by apply Subtype.ext; ext t; exact paths_apply ..
  rw [← h, Homeomorph.symm_apply_apply]; simp [up, backward]

-- Restricting the upstairs marked set to just zero does not work: a single turn
-- cannot lift with both endpoint values zero.
example : ¬ ∃ f : C(I, ℝ), f 0 = 0 ∧ f 1 = 0 ∧ wrap.comp f = wrap.comp (backward 1) := by
  rintro ⟨f, hf, h1, hq⟩
  have e : (f : I → ℝ) = backward 1 := cover.eq_of_comp_eq f.continuous (backward 1).continuous
    (congrArg DFunLike.coe hq) 1 (h1.trans (up 1).property.2.symm)
  have := (congrFun e 0).symm.trans hf; norm_num [backward] at this

-- In the disk model the boundary may move, but its image in the discrete fiber
-- cannot change sheet. Projection cannot accidentally identify two such classes.
open Metric
local notation "Disk" n => Subtype (Membership.mem (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
local notation "Rim" n => Set.ofPred (fun z : Disk n ↦ ‖Subtype.val z‖ = 1)

example {n : ℕ} (s : Rim n) (e : wrap ⁻¹' ({0} : Set UnitAddCircle))
    (f g : RelativeHomotopy.DiskMap s e) (d : Rim n) (h : f.val d.val ≠ g.val d.val) :
    (disks cover s e f).toClass ≠ (disks cover s e g).toClass := by
  intro eq; rw [← classes_mk, ← classes_mk] at eq
  have H := Quotient.exact ((classes cover s e).injective eq)
  obtain ⟨H⟩ := H
  let a : C(I, ℝ) := ⟨fun t ↦ H (t, d.val),
    H.continuous.comp (continuous_id.prodMk continuous_const)⟩
  have constant : ∀ t, wrap (a t) = 0 := fun t ↦ (H.prop t).1 d.property
  have same := cover.const_of_comp a.continuous (fun t u ↦ (constant t).trans (constant u).symm) 0 1
  exact h ((H.apply_zero d.val).symm.trans (same.trans (H.apply_one d.val)))

end RelativeCoveringTest
