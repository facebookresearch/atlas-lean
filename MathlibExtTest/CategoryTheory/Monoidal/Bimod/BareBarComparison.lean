/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Bimod.BareBarAugmentationComparison
import MathlibExt.CategoryTheory.Monoidal.Bimod.BareBarCarrierUnits

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

universe u v

open CategoryTheory Limits MonoidalCategory Opposite MonObj
open Bimod.BareBarCarrierGrouping Bimod.BareBarSimplicialComparison
open Bimod.BareBarAugmentationComparison
open scoped Simplicial

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (A B D : Mon C) (N : Bimod A B) (M : Bimod B D)

example : (comparisonIso A B D N M).hom.app (op ⦋0⦌) = 𝟙 (N.X ⊗ M.X) := by
  rw [comparisonIso_hom_app, degreeIso_zero]
  rfl

example : (comparisonIso A B D N M).hom.app (op ⦋1⦌) = (α_ N.X B.X M.X).hom := by
  rw [comparisonIso_hom_app]
  exact degreeIso_one_hom A B D N M

example :
    ((Bimod.BareStrictBar.bar A B D N M).σ (0 : Fin 3)).hom ≫
        (degreeIso A B D N M 3).hom =
      (degreeIso A B D N M 2).hom ≫
        N.X ◁ Monad.etaAtPos (Monad.tensorMonad B.X) 2 (Fin.last 2) M.X := by
  simpa only [Monad.barEtaAtPos_rev, Fin.rev_zero] using
    Bimod.BareBarCarrierDegeneracies.bar_degeneracy_intertwines A B D N M 2 (0 : Fin 3)

example :
    ((Bimod.BareStrictBar.bar A B D N M).δ (1 : Fin 4)).hom ≫
        (degreeIso A B D N M 2).hom =
      (degreeIso A B D N M 3).hom ≫
        N.X ◁ Monad.muAtPos (Monad.tensorMonad B.X) 2 (Fin.last 1) M.X := by
  have hi : (0 : Fin 2).succ.castSucc = (1 : Fin 4) := by decide
  have h := Bimod.BareBarCarrierMultiplications.bar_interior_face_intertwines
    A B D N M 2 (0 : Fin 2)
  rw [hi] at h
  simpa only [Monad.barMuAtPos_rev, Fin.rev_zero, Nat.reduceAdd] using h

example {q r : SimplexCategoryᵒᵖ} (f : q ⟶ r) :
    ((forgottenBarFunctor A B D).obj (N, M)).map f ≫
        (comparisonIso A B D N M).hom.app r =
      (comparisonIso A B D N M).hom.app q ≫
        (Bimod.BareBarMonoidalCoefficients.bar A B D N M).map f :=
  (comparisonIso A B D N M).hom.naturality f

section Augmentation

variable [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

example : (monoidalAugmented A B D N M).hom.app (op ⦋0⦌) = Bimod.tensorProjection N M :=
  monoidalAugmented_zero A B D N M

example : Nonempty (forgottenAugmented A B D N M ≅ monoidalAugmented A B D N M) :=
  ⟨augmentedIso A B D N M⟩

example {N N' : Bimod A B} {M M' : Bimod B D} (f : N ⟶ N') (g : M ⟶ M') :
    forgottenAugmentedMap A B D f g ≫ (augmentedIso A B D N' M').hom =
      (augmentedIso A B D N M).hom ≫ monoidalAugmentedMap A B D f g :=
  augmentedIso_naturality A B D f g

end Augmentation
