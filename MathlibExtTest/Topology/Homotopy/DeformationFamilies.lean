/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Homotopy.DeformationFamilies
import MathlibExt.Topology.Homotopy.MappingCylinder
import Mathlib.Topology.Instances.RatLemmas

/-! # Two distinct endpoint retractions and a non-locally-compact client -/

open Set Topology ContinuousMap Set.DeformationRetraction
open scoped unitInterval

noncomputable section
namespace DeformationFamilyTest

private abbrev axis : Set (ℝ × ℝ) := {z | z.2 = 0}
private abbrev half : I := ⟨1 / 2, by constructor <;> norm_num⟩

private def shear (a : ℝ) : axis.DeformationRetraction := by
  let r : C(I × (ℝ × ℝ), ℝ × ℝ) := ⟨fun p => (p.2.1 + a * p.1.val * p.2.2, (1 - p.1.val) * p.2.2),
    by fun_prop⟩
  refine ⟨r, ?_, ?_, ?_⟩
  · intro z; apply Prod.ext <;> simp [r]
  · intro z; change (1 - ((1 : I) : ℝ)) * z.2 = 0; simp
  · intro t z hz; change z.2 = 0 at hz; apply Prod.ext <;> simp [r, hz]

-- The retractions to the horizontal axis at the two ends genuinely differ. At the common
-- midpoint the outer + shear acts after the inner − shear, not the other way around.
example : ((shear 1).terminal (0, 1)).val = (1, 0) ∧
    ((shear (-1)).terminal (0, 1)).val = (-1, 0) ∧
    (interpolate (shear 1) (shear (-1)) half).val (half, (0, 1)) = (-1 / 4, 1 / 4) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [terminal_apply]; norm_num [shear]
  · rw [terminal_apply]; norm_num [shear]
  · rw [show half = (⟨1 / 2, by constructor <;> norm_num⟩ : I) from rfl, interpolate_half]
    apply Prod.ext <;> norm_num [shear, half]

-- Contraction of a space of choices does not mean this particular contraction fixes its
-- chosen endpoint throughout. With a vertical collapse the midpoint acts twice.
example : contractTo (shear 0) (half, shear 0) ≠ shear 0 := by
  intro h; have e := congrArg (fun r : axis.DeformationRetraction => (r.val (half, (0, 1))).2) h
  simp only [contractTo_apply, half, interpolate_half] at e
  norm_num [shear, half] at e

-- The middle retraction can be followed at the endpoint, as a map to the axis, even when
-- the terminal maps differ. Every intermediate deformation keeps the whole axis fixed.
example (s t : I) (a : ℝ) : (interpolate (shear 1) (shear (-1)) s).val (t, (a, 0)) = (a, 0) ∧
    ((terminalHomotopy (shear 1) (shear (-1))) (s, (a, 0))).val = (a, 0) := by
  refine ⟨(interpolate ..).fixed t rfl, ?_⟩
  exact (congrArg Subtype.val ((terminalHomotopy (shear 1) (shear (-1))).eq_fst s
    (show (a, 0) ∈ axis from rfl))).trans
      (congrArg Subtype.val ((shear 1).terminal_fixed ⟨(a, 0), rfl⟩))

private abbrev QX := ℚ × ℝ
private abbrev QA : Set QX := {z | z.2 = 0}
private def qr : QA.DeformationRetraction :=
  ⟨⟨fun p => (p.2.1, (1 - p.1.val) * p.2.2), by fun_prop⟩, fun z => by simp,
    fun z => by change (1 - ((1 : I) : ℝ)) * z.2 = 0; simp,
    fun t z hz => by
      refine Prod.ext rfl ?_; change (1 - t.val) * z.2 = z.2; rw [show z.2 = 0 from hz]; simp⟩

-- This example falls outside the usual locally-compact-domain requirement for joint
-- evaluation. Both the full space of choices and the fiber-preserving choices contract.
example : ¬ LocallyCompactSpace QX ∧ ContractibleSpace QA.DeformationRetraction ∧
    ContractibleSpace {r : QA.DeformationRetraction // ∀ t x, (r.val (t, x)).1 = x.1} := by
  refine ⟨?_, contractible_iff_nonempty.mpr ⟨qr⟩, (fiberwise_contractible_iff Prod.fst).mpr ?_⟩
  · intro h
    obtain ⟨K, hK, hi, _⟩ := exists_compact_subset isOpen_univ (mem_univ ((0 : ℚ), (0 : ℝ)))
    have ho := isOpenMap_fst _ (isOpen_interior (s := K))
    have hx : (0 : ℚ) ∈ interior (Prod.fst '' K) := interior_maximal (image_mono interior_subset) ho
      (mem_image_of_mem Prod.fst hi)
    rw [Rat.interior_compact_eq_empty (hK.image continuous_fst)] at hx; exact hx
  · exact ⟨qr, fun _ _ => rfl⟩

-- Requiring every point to stay over itself is a different constraint. No such
-- deformation onto the proper axis exists, although the unrestricted space is nonempty.
example : Nonempty axis.DeformationRetraction ∧
    ¬ ContractibleSpace {F : axis.DeformationRetraction //
      ∀ t x, id (F.val (t, x)) = id x} := by
  refine ⟨⟨shear 0⟩, fun h => ?_⟩
  obtain ⟨F, keep⟩ := (fiberwise_contractible_iff id).mp h
  have e := keep 1 (0, 1)
  have fin := F.finish (0, 1)
  change F.val (1, (0, 1)) = (0, 1) at e
  rw [e] at fin; exact (one_ne_zero : (1 : ℝ) ≠ 0) fin

-- The target deformation already built for a mapping cylinder gives a real client of
-- the space of choices. With a nonempty source, there are no choices onto the empty set.
example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    ContractibleSpace (range (MappingCylinder.target f)).DeformationRetraction :=
  contractible_iff_nonempty.mpr ⟨ofHomotopyRel (MappingCylinder.deformation f)
    (fun x => mem_range_self (MappingCylinder.retract f x))⟩

example : ¬ ContractibleSpace (∅ : Set ℝ).DeformationRetraction := by
  intro h; obtain ⟨F⟩ := contractible_iff_nonempty.mp h; exact F.finish 0

end DeformationFamilyTest
