/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.LocalHopfNatTrans

/-!
# Actual local Hopf support under monoidal natural isomorphisms

A monoidal natural isomorphism transports the actual unit and tensor
comparison isomorphisms. In particular the two square/triple support
properties on a source Hopf object are equivalent. The native full
supported categories are equivalent by the identity on original
objects and original morphisms.

No comparison invertibility on the second functor is supplied; it
is derived from the actual monoidal natural isomorphism.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal

universe uC vC uD vD

namespace CategoryTheory.Hopf.LocalImage

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type uD} [Category.{vD} D] [MonoidalCategory D] [BraidedCategory D]
  (F G : C ⥤ D) [F.LaxMonoidal] [G.LaxMonoidal] [F.LaxBraided] [G.LaxBraided]
  (e : F ≅ G) [NatTrans.IsMonoidal e.hom]

/-- The actual second unit comparison is invertible by native monoidal unit naturality. -/
theorem unit_isIso_of_monoidalNatIso [IsIso (ε F)] : IsIso (ε G) := by
  rw [← NatTrans.IsMonoidal.unit (τ := e.hom)]
  infer_instance

/-- The actual second tensor comparison is the canonical conjugate of the first one. -/
theorem tensor_eq_of_monoidalNatIso (X Y : C) :
    μ G X Y = (tensorIso (e.app X) (e.app Y)).inv ≫
      μ F X Y ≫ e.hom.app (X ⊗ Y) := by
  apply (cancel_epi (tensorIso (e.app X) (e.app Y)).hom).mp
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact (NatTrans.IsMonoidal.tensor (τ := e.hom) X Y).symm

/-- Native monoidal naturality earns invertibility of the actual second tensor comparison. -/
theorem tensor_isIso_of_monoidalNatIso (X Y : C) [IsIso (μ F X Y)] :
    IsIso (μ G X Y) := by
  rw [tensor_eq_of_monoidalNatIso F G e X Y]
  infer_instance

variable [IsIso (ε F)] [IsIso (ε G)]

/-- The actual local square and triple support transfers through the monoidal natural isomorphism. -/
theorem supports_of_monoidalNatIso (A : Hopf C) (h : Supports F A) : Supports G A := by
  letI : IsIso (μ F A.X A.X) := h.1
  letI : IsIso (μ F A.X (A.X ⊗ A.X)) := h.2
  exact ⟨tensor_isIso_of_monoidalNatIso F G e A.X A.X,
    tensor_isIso_of_monoidalNatIso F G e A.X (A.X ⊗ A.X)⟩

/-- The original source object supports either functor exactly when it supports the other. -/
theorem supports_iff_monoidalNatIso (A : Hopf C) : Supports F A ↔ Supports G A :=
  ⟨supports_of_monoidalNatIso F G e A, supports_of_monoidalNatIso G F e.symm A⟩

/-- Actual support transfer gives a native functor on the original supported source categories. -/
def supportFunctor : Supported F ⥤ Supported G :=
  (Supports G : ObjectProperty (Hopf C)).lift
    (Supports F : ObjectProperty (Hopf C)).ι
    (fun A => supports_of_monoidalNatIso F G e A.obj A.property)

/-- The original source object is retained exactly under support transfer. -/
@[simp] theorem supportFunctor_obj (A : Supported F) :
    ((supportFunctor F G e).obj A).obj = A.obj := rfl

/-- The original source Hopf morphism is retained under support transfer. -/
@[simp] theorem supportFunctor_map {A B : Supported F} (h : A ⟶ B) :
    ((supportFunctor F G e).map h).hom = h.hom := rfl

/-- The supported source categories are equivalent using the actual monoidal source-functor isomorphism. -/
def supportEquivalence : Supported F ≌ Supported G where
  functor := supportFunctor F G e
  inverse := supportFunctor G F e.symm
  unitIso := NatIso.ofComponents
    (fun A => ObjectProperty.isoMk (Iso.refl A.obj))
    (fun {A B} h => by
      apply (Supports F : ObjectProperty (Hopf C)).ι.map_injective
      rfl)
  counitIso := NatIso.ofComponents
    (fun A => ObjectProperty.isoMk (Iso.refl A.obj))
    (fun {A B} h => by
      apply (Supports G : ObjectProperty (Hopf C)).ι.map_injective
      rfl)

/-- Support-equivalence unit components retain the actual identity Hopf map. -/
@[simp] theorem supportEquivalence_unit_hom (A : Supported F) :
    ((supportEquivalence F G e).unitIso.hom.app A).hom = 𝟙 A.obj := rfl

/-- Support-equivalence counit components retain the actual identity Hopf map. -/
@[simp] theorem supportEquivalence_counit_hom (A : Supported G) :
    ((supportEquivalence F G e).counitIso.hom.app A).hom = 𝟙 A.obj := rfl

end CategoryTheory.Hopf.LocalImage
