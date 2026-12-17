/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOneSuccessor

/-!
# Original successor transitions and the canonical sequential cokernel comparison

The actual tower transitions give a natural map from the successor tower to
the original tower. Dropping the first product coordinate and applying this
map gives the shift term in the native Roos difference. The induced cokernel
map is therefore exactly the inverse of the earned successor comparison.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C]

/-- The original inverse-tower transitions, with no chosen inverses. -/
def sequentialSuccessorTransition (A : ℕᵒᵖ ⥤ C) : sequentialSuccessorTower A ⟶ A where
  app i := A.map ((homOfLE (Nat.le_succ i.unop)).op)
  naturality i j f := by
    change A.map (sequentialSuccessorIndex.map f) ≫
        A.map ((homOfLE (Nat.le_succ j.unop)).op) =
      A.map ((homOfLE (Nat.le_succ i.unop)).op) ≫ A.map f
    have h : sequentialSuccessorIndex.map f ≫
        ((homOfLE (Nat.le_succ j.unop)).op) =
      ((homOfLE (Nat.le_succ i.unop)).op) ≫ f := Subsingleton.elim _ _
    exact (A.map_comp (sequentialSuccessorIndex.map f)
      ((homOfLE (Nat.le_succ j.unop)).op)).symm.trans
      ((congrArg (fun g : op (i.unop + 1) ⟶ j => A.map g) h).trans
        (A.map_comp ((homOfLE (Nat.le_succ i.unop)).op) f))

@[simp]
theorem sequentialSuccessorTransition_app (A : ℕᵒᵖ ⥤ C) (n : ℕ) :
    (sequentialSuccessorTransition A).app (op n) =
      A.map ((homOfLE (Nat.le_succ n)).op) := rfl

/-- The original transitions are natural in every actual coefficient map. -/
theorem sequentialSuccessorTransition_naturality {A B : ℕᵒᵖ ⥤ C} (α : A ⟶ B) :
    sequentialSuccessorMap α ≫ sequentialSuccessorTransition B =
      sequentialSuccessorTransition A ≫ α := by
  ext i
  change α.app (op (i.unop + 1)) ≫ B.map ((homOfLE (Nat.le_succ i.unop)).op) =
    A.map ((homOfLE (Nat.le_succ i.unop)).op) ≫ α.app (op i.unop)
  exact (α.naturality ((homOfLE (Nat.le_succ i.unop)).op)).symm

def sequentialSuccessorTransitionNat : sequentialSuccessorFunctor (C := C) ⟶ 𝟭 _ where
  app := sequentialSuccessorTransition
  naturality {A B} α := sequentialSuccessorTransition_naturality α

section Cokernels

variable [Preadditive C] [HasCountableProducts C] [HasCokernels C] (A : ℕᵒᵖ ⥤ C)

/-- The successor transition product and the actual Roos difference sum to identity. -/
theorem sequentialSuccessorDrop_transition_difference :
    sequentialSuccessorDrop A ≫ sequentialProductMap (sequentialSuccessorTransition A) +
      sequentialDifference A = 𝟙 _ := by
  apply Pi.hom_ext
  intro n
  rw [Preadditive.add_comp, Category.assoc, sequentialProductMap_π,
    ← Category.assoc, sequentialSuccessorDrop_π]
  simp only [sequentialSuccessorTransition_app, sequentialDifference_π, Category.id_comp]
  exact (add_comm _ _).trans (sub_add_cancel _ _)

/-- On the original cokernel the shifted transition product is the quotient itself. -/
theorem sequentialSuccessorDrop_transition_limOneπ :
    sequentialSuccessorDrop A ≫ sequentialProductMap (sequentialSuccessorTransition A) ≫
      sequentialLimOneπ A = sequentialLimOneπ A := by
  have h := congrArg (fun f : sequentialProduct A ⟶ sequentialProduct A =>
    f ≫ sequentialLimOneπ A) (sequentialSuccessorDrop_transition_difference A)
  simpa only [Preadditive.add_comp, Category.assoc,
    sequentialDifference_comp_limOneπ, add_zero, Category.id_comp] using h

/-- The forward successor comparison followed by the original transition map is identity. -/
theorem sequentialLimOneSuccessorIso_hom_transition :
    (sequentialLimOneSuccessorIso A).hom ≫
      sequentialLimOneMap (sequentialSuccessorTransition A) = 𝟙 _ := by
  apply (cancel_epi (sequentialLimOneπ A)).1
  simp only [Category.assoc, sequentialLimOneSuccessorIso_hom_π_assoc,
    sequentialLimOneSuccessorIso_hom_π, sequentialLimOneπ_comp_map, Category.comp_id]
  exact sequentialSuccessorDrop_transition_limOneπ A

/-- The original transition map induces exactly the inverse successor comparison. -/
theorem sequentialLimOneSuccessorTransition_map :
    sequentialLimOneMap (sequentialSuccessorTransition A) =
      (sequentialLimOneSuccessorIso A).inv := by
  apply (cancel_epi (sequentialLimOneSuccessorIso A).hom).1
  rw [sequentialLimOneSuccessorIso_hom_transition, Iso.hom_inv_id]

end Cokernels

end CategoryTheory.Limits
