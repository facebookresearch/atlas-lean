/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Functor.NonnegativeEIntExtension

/-!
# Naturality of extended nonnegative diagrams
Graph: new
Place: CategoryTheory/homological-algebra/complexes-and-homology

A map of natural diagrams extends by zero to integer indices. If it also
commutes with the two maps to target objects, it extends to the completed
diagrams on `EInt`. The component at the top is the given target map;
finite nonnegative components retain the original natural transformation.
-/

@[expose] public noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasZeroMorphisms C]
  {F G : ℕ ⥤ C}

/-- The component of a map between integer zero extensions. -/
def nonnegativeIntExtensionMapComponent (η : F ⟶ G) (z : ℤ) :
    nonnegativeIntObj F z ⟶ nonnegativeIntObj G z :=
  if h : 0 ≤ z then
    (nonnegativeIntObjIso F z h).hom ≫ η.app z.toNat ≫
      (nonnegativeIntObjIso G z h).inv
  else 0

/-- A natural transformation of natural diagrams extends by zero to the integers. -/
def nonnegativeIntExtensionMap (η : F ⟶ G) :
    nonnegativeIntExtension F ⟶ nonnegativeIntExtension G where
  app z := nonnegativeIntExtensionMapComponent η z
  naturality a b f := by
    have hab : a ≤ b := leOfHom f
    by_cases ha : 0 ≤ a
    · have hb : 0 ≤ b := ha.trans hab
      simp only [nonnegativeIntExtension, nonnegativeIntExtensionMapComponent,
        nonnegativeIntMap, dif_pos ha, dif_pos hb, Category.assoc,
        Iso.inv_hom_id_assoc]
      simpa only [Category.assoc] using
        congrArg (fun g => (nonnegativeIntObjIso F a ha).hom ≫ g ≫
          (nonnegativeIntObjIso G b hb).inv)
          (η.naturality (homOfLE (Int.toNat_le_toNat hab)))
    · simp only [nonnegativeIntExtension, nonnegativeIntExtensionMapComponent,
        nonnegativeIntMap, dif_neg ha, zero_comp]

variable {X Y : C}
  (ιF : F ⟶ (Functor.const ℕ).obj X) (ιG : G ⟶ (Functor.const ℕ).obj Y)

/-- Extend a map of diagrams and target objects to the two-ended completion. -/
def nonnegativeEIntExtensionMap (η : F ⟶ G) (f : X ⟶ Y)
    (h : ∀ n : ℕ, η.app n ≫ ιG.app n = ιF.app n ≫ f) :
    nonnegativeEIntExtension F X ιF ⟶ nonnegativeEIntExtension G Y ιG where
  app i := by
    induction i using WithBotTop.rec with
    | bot => exact 0
    | coe z => exact (nonnegativeIntExtensionMap η).app z
    | top => exact f
  naturality i j u := by
    induction i using WithBotTop.rec <;> induction j using WithBotTop.rec
    all_goals try cat_disch
    case coe.coe a b =>
      exact (nonnegativeIntExtensionMap η).naturality
        (homOfLE (show a ≤ b by simpa using leOfHom u))
    case coe.top z =>
      by_cases hz : 0 ≤ z
      · simp only [nonnegativeEIntExtension, nonnegativeEIntMap,
          nonnegativeIntToTopMap, nonnegativeIntExtensionMap,
          nonnegativeIntExtensionMapComponent, dif_pos hz, Category.assoc,
          Iso.inv_hom_id_assoc]
        exact (congrArg (fun g => (nonnegativeIntObjIso F z hz).hom ≫ g) (h z.toNat)).symm
      · simp only [nonnegativeEIntExtension, nonnegativeEIntMap,
          nonnegativeIntToTopMap, nonnegativeIntExtensionMap,
          nonnegativeIntExtensionMapComponent, dif_neg hz, zero_comp, comp_zero]

/-- The top component remains the specified target map. -/
@[simp]
lemma nonnegativeEIntExtensionMap_app_top (η : F ⟶ G) (f : X ⟶ Y)
    (h : ∀ n : ℕ, η.app n ≫ ιG.app n = ιF.app n ≫ f) :
    (nonnegativeEIntExtensionMap ιF ιG η f h).app ⊤ = f := rfl

end CategoryTheory.Functor
