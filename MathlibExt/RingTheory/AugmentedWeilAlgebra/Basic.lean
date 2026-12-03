/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Augmented Weil algebras

An augmented Weil algebra over a field `𝕜` is a commutative `𝕜`-algebra `W`, finite as a
`𝕜`-module, with an augmentation `ε : W →ₐ[𝕜] 𝕜` and a natural number `order` such that
`(ker ε) ^ (order + 1) = ⊥`. The bound `order` is part of the data and need not be the least such
bound. The field lies in `Type v` and the carrier in `Type (max u v)`.

A morphism `A ⟶ B` is a `𝕜`-algebra map `f : A → B` with `B.augmentation ∘ f = A.augmentation`;
the bound `order` imposes no condition on morphisms. The category is induced from the over
category of `CommAlgCat 𝕜` at `ULift.{u} 𝕜`, the field lifted to the carrier universe, along
`W ↦ (a ↦ ULift.up (W.augmentation a))`. `homEquiv` identifies morphisms with
augmentation-preserving algebra maps, and `isoMk` makes isomorphisms from augmentation-preserving
algebra equivalences.
-/

@[expose] public section

open CategoryTheory

universe u v

/-- An augmented Weil algebra over a field `𝕜`: a commutative `𝕜`-algebra `carrier`, with
underlying type in `Type (max u v)`, that is finite as a `𝕜`-module, together with an
augmentation `augmentation : carrier →ₐ[𝕜] 𝕜` and a natural number `order` such that
`RingHom.ker augmentation ^ (order + 1) = ⊥`. The bound `order` is data and need not be the
least such bound. -/
structure AugmentedWeilAlgebra (𝕜 : Type v) [Field 𝕜] where
  /-- The commutative `𝕜`-algebra, with underlying type in `Type (max u v)`. -/
  carrier : CommAlgCat.{max u v} 𝕜
  /-- The augmentation, an algebra map to `𝕜`. -/
  augmentation : carrier →ₐ[𝕜] 𝕜
  /-- The carrier is a finite `𝕜`-module. -/
  moduleFinite : Module.Finite 𝕜 carrier
  /-- The chosen bound: the `(order + 1)`-st power of the augmentation ideal vanishes. -/
  order : ℕ
  /-- `RingHom.ker augmentation ^ (order + 1) = ⊥`. -/
  augmentationKernel_pow_succ : RingHom.ker augmentation ^ (order + 1) = ⊥

namespace AugmentedWeilAlgebra

variable {𝕜 : Type v} [Field 𝕜]

/-- The carrier of an augmented Weil algebra is a finite `𝕜`-module. -/
instance (W : AugmentedWeilAlgebra.{u} 𝕜) : Module.Finite 𝕜 W.carrier :=
  W.moduleFinite

/-- The augmentation of an augmented Weil algebra is surjective. -/
theorem augmentation_surjective (W : AugmentedWeilAlgebra.{u} 𝕜) :
    Function.Surjective W.augmentation :=
  fun r ↦ ⟨algebraMap 𝕜 W.carrier r, W.augmentation.commutes r⟩

/-- Every element of the augmentation ideal of an augmented Weil algebra is nilpotent:
`RingHom.ker W.augmentation ≤ nilradical W.carrier`. -/
theorem ker_augmentation_le_nilradical (W : AugmentedWeilAlgebra.{u} 𝕜) :
    RingHom.ker W.augmentation ≤ nilradical W.carrier := fun x hx ↦
  mem_nilradical.mpr ⟨W.order + 1, by
    simpa [W.augmentationKernel_pow_succ] using Ideal.pow_mem_pow hx (W.order + 1)⟩

/-- The augmentation followed by the lift to the carrier universe: the algebra map
`W.carrier →ₐ[𝕜] ULift.{u} 𝕜` sending `a` to `ULift.up (W.augmentation a)`. -/
def liftedAugmentation (W : AugmentedWeilAlgebra.{u} 𝕜) : W.carrier →ₐ[𝕜] ULift.{u} 𝕜 :=
  ULift.algEquiv.symm.toAlgHom.comp W.augmentation

/-- `W.liftedAugmentation a = ULift.up (W.augmentation a)`. -/
@[simp]
theorem liftedAugmentation_apply (W : AugmentedWeilAlgebra.{u} 𝕜) (a : W.carrier) :
    W.liftedAugmentation a = ULift.up (W.augmentation a) := rfl

/-- Lowering the lifted augmentation recovers the augmentation:
`ULift.algEquiv.toAlgHom.comp W.liftedAugmentation = W.augmentation`. -/
@[simp]
theorem down_comp_liftedAugmentation (W : AugmentedWeilAlgebra.{u} 𝕜) :
    ULift.algEquiv.toAlgHom.comp W.liftedAugmentation = W.augmentation := by
  ext a
  rfl

/-- The augmented Weil algebra `W` as the object `W.liftedAugmentation : W.carrier ⟶ ULift 𝕜`
of the over category of `CommAlgCat 𝕜` at `ULift.{u} 𝕜`. -/
def toOver (W : AugmentedWeilAlgebra.{u} 𝕜) : Over (CommAlgCat.of 𝕜 (ULift.{u} 𝕜)) :=
  Over.mk (CommAlgCat.ofHom W.liftedAugmentation)

/-- The category of augmented Weil algebras, induced from the over category of `CommAlgCat 𝕜`
at `ULift.{u} 𝕜` along `toOver`. A morphism `A ⟶ B` is a `𝕜`-algebra map `f` with
`B.augmentation ∘ f = A.augmentation` (see `homEquiv`), and morphisms compose as algebra maps. -/
instance : Category (AugmentedWeilAlgebra.{u} 𝕜) :=
  inferInstanceAs <| Category
    (InducedCategory (Over (CommAlgCat.of 𝕜 (ULift.{u} 𝕜)))
      (fun W : AugmentedWeilAlgebra.{u} 𝕜 => W.toOver))

/-- The functor to the over category of `CommAlgCat 𝕜` at `ULift.{u} 𝕜`, sending `W` to
`W.toOver` and a morphism to its algebra map; it is full and faithful. -/
def toOverFunctor : AugmentedWeilAlgebra.{u} 𝕜 ⥤ Over (CommAlgCat.of 𝕜 (ULift.{u} 𝕜)) :=
  inducedFunctor (fun W : AugmentedWeilAlgebra.{u} 𝕜 => W.toOver)

/-- `toOverFunctor` is full. -/
instance : (toOverFunctor.{u} (𝕜 := 𝕜)).Full :=
  (fullyFaithfulInducedFunctor (fun W : AugmentedWeilAlgebra.{u} 𝕜 => W.toOver)).full

/-- `toOverFunctor` is faithful. -/
instance : (toOverFunctor.{u} (𝕜 := 𝕜)).Faithful :=
  (fullyFaithfulInducedFunctor (fun W : AugmentedWeilAlgebra.{u} 𝕜 => W.toOver)).faithful

/-- The faithful forgetful functor to `CommAlgCat 𝕜`, sending `W` to `W.carrier` and a morphism
to its algebra map. -/
def forgetToCommAlgCat : AugmentedWeilAlgebra.{u} 𝕜 ⥤ CommAlgCat.{max u v} 𝕜 :=
  toOverFunctor ⋙ Over.forget _

/-- `forgetToCommAlgCat` is faithful. -/
instance : (forgetToCommAlgCat.{u} (𝕜 := 𝕜)).Faithful := by
  dsimp [forgetToCommAlgCat]
  infer_instance

/-- `forgetToCommAlgCat.obj W = W.carrier`. -/
@[simp]
theorem forgetToCommAlgCat_obj (W : AugmentedWeilAlgebra.{u} 𝕜) :
    forgetToCommAlgCat.obj W = W.carrier := rfl

/-- The algebra map of a morphism `f : A ⟶ B` preserves the augmentations:
`B.augmentation.comp (forgetToCommAlgCat.map f).hom = A.augmentation`. -/
theorem augmentation_comm {A B : AugmentedWeilAlgebra.{u} 𝕜} (f : A ⟶ B) :
    B.augmentation.comp (forgetToCommAlgCat.map f).hom = A.augmentation := by
  apply AlgHom.ext
  intro a
  have h := congrArg (fun g : A.toOver.left ⟶ CommAlgCat.of 𝕜 (ULift.{u} 𝕜) =>
    (g.hom a).down) f.hom.w
  exact h

/-- The morphism `A ⟶ B` with algebra map `f : A.carrier →ₐ[𝕜] B.carrier`, given
`hf : B.augmentation.comp f = A.augmentation`. -/
def homMk {A B : AugmentedWeilAlgebra.{u} 𝕜} (f : A.carrier →ₐ[𝕜] B.carrier)
    (hf : B.augmentation.comp f = A.augmentation) : A ⟶ B := by
  refine InducedCategory.homMk (Over.homMk (CommAlgCat.ofHom f) ?_)
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro a
  change ULift.up (B.augmentation (f a)) = ULift.up (A.augmentation a)
  exact congrArg ULift.up (DFunLike.congr_fun hf a)

/-- The algebra map of `homMk f hf` is `f`. -/
@[simp]
theorem forgetToCommAlgCat_map_homMk {A B : AugmentedWeilAlgebra.{u} 𝕜}
    (f : A.carrier →ₐ[𝕜] B.carrier) (hf : B.augmentation.comp f = A.augmentation) :
    (forgetToCommAlgCat.map (homMk f hf)).hom = f := rfl

/-- Morphisms `A ⟶ B` correspond to the algebra maps `f : A.carrier →ₐ[𝕜] B.carrier` with
`B.augmentation.comp f = A.augmentation`: the equivalence sends a morphism to its algebra map,
and its inverse sends `⟨f, hf⟩` to `homMk f hf`. -/
def homEquiv (A B : AugmentedWeilAlgebra.{u} 𝕜) :
    (A ⟶ B) ≃ {f : A.carrier →ₐ[𝕜] B.carrier // B.augmentation.comp f = A.augmentation} where
  toFun f := ⟨(forgetToCommAlgCat.map f).hom, augmentation_comm f⟩
  invFun f := homMk f.1 f.2
  left_inv f := by
    apply InducedCategory.hom_ext
    apply Over.OverMorphism.ext
    apply CommAlgCat.hom_ext
    rfl
  right_inv f := by
    apply Subtype.ext
    rfl

/-- Two morphisms `A ⟶ B` with the same algebra map are equal. -/
@[ext]
theorem hom_ext {A B : AugmentedWeilAlgebra.{u} 𝕜} {f g : A ⟶ B}
    (h : (forgetToCommAlgCat.map f).hom = (forgetToCommAlgCat.map g).hom) : f = g :=
  (homEquiv A B).injective (Subtype.ext h)

/-- The isomorphism `A ≅ B` with forward algebra map `e` and inverse algebra map `e.symm`, for an
algebra equivalence `e : A.carrier ≃ₐ[𝕜] B.carrier` with
`he : B.augmentation.comp e.toAlgHom = A.augmentation`. -/
def isoMk {A B : AugmentedWeilAlgebra.{u} 𝕜} (e : A.carrier ≃ₐ[𝕜] B.carrier)
    (he : B.augmentation.comp e.toAlgHom = A.augmentation) : A ≅ B := by
  refine InducedCategory.isoMk (Over.isoMk (CommAlgCat.isoMk e) ?_)
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro a
  change ULift.up (B.augmentation (e a)) = ULift.up (A.augmentation a)
  exact congrArg ULift.up (DFunLike.congr_fun he a)

/-- The forward algebra map of `isoMk e he` is `e`. -/
@[simp]
theorem forgetToCommAlgCat_map_isoMk_hom {A B : AugmentedWeilAlgebra.{u} 𝕜}
    (e : A.carrier ≃ₐ[𝕜] B.carrier) (he : B.augmentation.comp e.toAlgHom = A.augmentation) :
    (forgetToCommAlgCat.map (isoMk e he).hom).hom = e.toAlgHom := rfl

/-- The inverse algebra map of `isoMk e he` is `e.symm`. -/
@[simp]
theorem forgetToCommAlgCat_map_isoMk_inv {A B : AugmentedWeilAlgebra.{u} 𝕜}
    (e : A.carrier ≃ₐ[𝕜] B.carrier) (he : B.augmentation.comp e.toAlgHom = A.augmentation) :
    (forgetToCommAlgCat.map (isoMk e he).inv).hom = e.symm.toAlgHom := rfl

end AugmentedWeilAlgebra
