/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.ModuleRoosCoordinates
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOneOffset

/-!
# Original module Roos vanishing for eventually epimorphic transitions

The original tower may have arbitrary initial transitions. Its finite-offset
Roos cokernel is the same original cokernel by the earned successor comparison.
After the stated cutoff, the existing recursive element solution makes its
difference epi. This proves vanishing of the original cokernel and epimorphy
of the original whole product difference, without linear transition sections.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.Limits

variable {R : Type u} [Ring R] (A : ℕᵒᵖ ⥤ ModuleCat.{v} R) (N : ℕ)
    (hA : ∀ m : ℕ, N ≤ m → Epi (A.map (homOfLE (Nat.le_succ m)).op))

include N hA

/-- Every original transition of the displayed offset tower is epic. -/
theorem moduleRoos_offset_transition_epi (m : ℕ) :
    Epi ((sequentialOffsetTower A N).map (homOfLE (Nat.le_succ m)).op) := by
  change Epi (A.map (homOfLE (Nat.le_succ (N + m))).op)
  exact hA (N + m) (Nat.le_add_right N m)

/-- Eventual epimorphy kills the same original Roos cokernel. -/
theorem moduleRoos_limOne_isZero_eventually : IsZero (sequentialLimOne A) := by
  have h : IsZero (sequentialLimOne (sequentialOffsetTower A N)) :=
    moduleRoos_limOne_isZero (sequentialOffsetTower A N)
      (moduleRoos_offset_transition_epi A N hA)
  exact h.of_iso (sequentialLimOneOffsetIso A N)

/-- The original whole product difference is epic, including its arbitrary finite prefix. -/
theorem moduleRoos_difference_epi_eventually : Epi (sequentialDifference A) := by
  apply Preadditive.epi_of_cokernel_zero
  exact (moduleRoos_limOne_isZero_eventually A N hA).eq_of_tgt _ _

/-- One actual original product element solves ALL the original difference equations. -/
theorem moduleRoos_exists_whole_solution (b : (sequentialProduct A : ModuleCat.{v} R)) :
    ∃ a : (sequentialProduct A : ModuleCat.{v} R), (sequentialDifference A).hom a = b ∧
      ∀ m : ℕ,
        (Pi.π (fun m : ℕ => A.obj (op m)) m).hom a -
            (A.map (homOfLE (Nat.le_succ m)).op).hom
              ((Pi.π (fun m : ℕ => A.obj (op m)) (m + 1)).hom a) =
          (Pi.π (fun m : ℕ => A.obj (op m)) m).hom b := by
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective _).mp
    (moduleRoos_difference_epi_eventually A N hA) b
  refine ⟨a, ha, ?_⟩
  intro m
  have hd := congrArg
    (fun f : sequentialProduct A ⟶ A.obj (op m) => f.hom a)
    (sequentialDifference_π A m)
  have hb := congrArg (fun x => (Pi.π (fun m : ℕ => A.obj (op m)) m).hom x) ha
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sub,
    LinearMap.sub_apply] using hd.symm.trans hb

end CategoryTheory.Limits
