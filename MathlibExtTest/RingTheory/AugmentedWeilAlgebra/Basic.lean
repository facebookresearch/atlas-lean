/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.AugmentedWeilAlgebra.Basic

/-!
# Tests for augmented Weil algebras and their morphisms

The field and the carrier universes are independent. The examples exercise the lifted
augmentation, nilpotence of the augmentation ideal, the correspondence between morphisms and
augmentation-preserving algebra maps in both directions, and both algebra maps of `isoMk`.
-/

open CategoryTheory AugmentedWeilAlgebra

namespace MathlibExtTest.RingTheory.AugmentedWeilAlgebra.Basic

universe u v

variable {𝕜 : Type v} [Field 𝕜] (W : AugmentedWeilAlgebra.{u} 𝕜)

example : (W.carrier : Type (max u v)) = W.carrier := rfl

example : Module.Finite 𝕜 W.carrier := inferInstance

example : RingHom.ker W.augmentation ^ (W.order + 1) = ⊥ := W.augmentationKernel_pow_succ

example (r : 𝕜) : ∃ a : W.carrier, W.augmentation a = r := W.augmentation_surjective r

/-- An element of the augmentation ideal is nilpotent, with exponent `W.order + 1`. -/
example (x : W.carrier) (hx : W.augmentation x = 0) : IsNilpotent x :=
  mem_nilradical.mp (W.ker_augmentation_le_nilradical (RingHom.mem_ker.mpr hx))

example (a : W.carrier) : W.liftedAugmentation a = ULift.up (W.augmentation a) :=
  W.liftedAugmentation_apply a

example : ULift.algEquiv.toAlgHom.comp W.liftedAugmentation = W.augmentation :=
  W.down_comp_liftedAugmentation

example : W.toOver.left = W.carrier := rfl

example (a : W.carrier) : (W.toOver.hom.hom a).down = W.augmentation a := rfl

example : toOverFunctor.obj W = W.toOver := rfl

example : (toOverFunctor.{u} (𝕜 := 𝕜)).Full := inferInstance

example : (toOverFunctor.{u} (𝕜 := 𝕜)).Faithful := inferInstance

example : (forgetToCommAlgCat.{u} (𝕜 := 𝕜)).Faithful := inferInstance

example : forgetToCommAlgCat.obj W = W.carrier := forgetToCommAlgCat_obj W

variable {A B C D : AugmentedWeilAlgebra.{u} 𝕜}

example (f : A ⟶ B) : (toOverFunctor.map f).left = forgetToCommAlgCat.map f := rfl

example (f : A ⟶ B) (a : A.carrier) :
    B.augmentation ((forgetToCommAlgCat.map f).hom a) = A.augmentation a :=
  DFunLike.congr_fun (augmentation_comm f) a

example (f : A.carrier →ₐ[𝕜] B.carrier) (hf : B.augmentation.comp f = A.augmentation) :
    (forgetToCommAlgCat.map (homMk f hf)).hom = f :=
  forgetToCommAlgCat_map_homMk f hf

example (f : A ⟶ B) : (homEquiv A B f).1 = (forgetToCommAlgCat.map f).hom := rfl

example (f : A.carrier →ₐ[𝕜] B.carrier) (hf : B.augmentation.comp f = A.augmentation) :
    (homEquiv A B).symm ⟨f, hf⟩ = homMk f hf := rfl

example (f : A ⟶ B) : (homEquiv A B).symm (homEquiv A B f) = f :=
  (homEquiv A B).symm_apply_apply f

example (f : {f : A.carrier →ₐ[𝕜] B.carrier // B.augmentation.comp f = A.augmentation}) :
    homEquiv A B ((homEquiv A B).symm f) = f :=
  (homEquiv A B).apply_symm_apply f

example : (homEquiv A A (𝟙 A)).1 = AlgHom.id 𝕜 A.carrier := rfl

example (f : A ⟶ B) (g : B ⟶ C) :
    (homEquiv A C (f ≫ g)).1 = (homEquiv B C g).1.comp (homEquiv A B f).1 := rfl

example (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) : (f ≫ g) ≫ h = f ≫ g ≫ h := Category.assoc f g h

/-- Morphisms with equal algebra maps are equal. -/
example (f g : A ⟶ B)
    (h : ∀ a, (forgetToCommAlgCat.map f).hom a = (forgetToCommAlgCat.map g).hom a) : f = g :=
  hom_ext (AlgHom.ext h)

example (e : A.carrier ≃ₐ[𝕜] B.carrier) (he : B.augmentation.comp e.toAlgHom = A.augmentation) :
    (forgetToCommAlgCat.map (isoMk e he).hom).hom = e.toAlgHom :=
  forgetToCommAlgCat_map_isoMk_hom e he

example (e : A.carrier ≃ₐ[𝕜] B.carrier) (he : B.augmentation.comp e.toAlgHom = A.augmentation) :
    (forgetToCommAlgCat.map (isoMk e he).inv).hom = e.symm.toAlgHom :=
  forgetToCommAlgCat_map_isoMk_inv e he

/-- The inverse of `isoMk e he` preserves augmentations: `A.augmentation (e.symm b) =
B.augmentation b`. -/
example (e : A.carrier ≃ₐ[𝕜] B.carrier) (he : B.augmentation.comp e.toAlgHom = A.augmentation)
    (b : B.carrier) : A.augmentation (e.symm b) = B.augmentation b := by
  have h := DFunLike.congr_fun (augmentation_comm (isoMk e he).inv) b
  rwa [forgetToCommAlgCat_map_isoMk_inv] at h

example (e : A.carrier ≃ₐ[𝕜] B.carrier) (he : B.augmentation.comp e.toAlgHom = A.augmentation) :
    (isoMk e he).hom ≫ (isoMk e he).inv = 𝟙 A := (isoMk e he).hom_inv_id

example (e : A.carrier ≃ₐ[𝕜] B.carrier) (he : B.augmentation.comp e.toAlgHom = A.augmentation) :
    (isoMk e he).inv ≫ (isoMk e he).hom = 𝟙 B := (isoMk e he).inv_hom_id

end MathlibExtTest.RingTheory.AugmentedWeilAlgebra.Basic
