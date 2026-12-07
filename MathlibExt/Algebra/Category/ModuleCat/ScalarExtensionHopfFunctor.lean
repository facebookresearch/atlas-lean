/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import MathlibExt.CategoryTheory.Monoidal.LocalHopfFunctor

/-!
# Native module Hopf functors for arbitrary scalar extension

The existing native monoidal scalar-extension functor preserves the
native tensor braiding. Its actual tensor isomorphisms therefore
construct functors on native module bimonoids and Hopf objects.
Their antipodes are the actual extended source antipodes, and all
output laws are constructed by the existing native image functors.

This is the native common scalar/carrier world. Original independent
worlds remain in the scalar homology comparison interfaces and may
be represented by the existing scalar-lift views. No flatness of the
scalar ring homomorphism is required here.
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct ModuleCat.ChangeOfRings

universe u

namespace ModuleCat.ScalarBaseChange

variable {R S : Type u} [CommRing R] [CommRing S]
local notation "E" => ModuleCat.extendScalars

/-- Native scalar distribution preserves the actual source and target tensor braidings. -/
theorem nativeExtension_braiding (f : R →+* S) (M N : ModuleCat.{u} R) :
    (E f).map (β_ M N).hom ≫ δ (E f) N M =
      δ (E f) M N ≫ (β_ ((E f).obj M) ((E f).obj N)).hom := by
  letI : Algebra R S := f.toAlgebra
  apply ModuleCat.ExtendScalars.hom_ext
  intro z
  change δ (E f) N M ((E f).map (β_ M N).hom ((1 : S) ⊗ₜ[R,f] z)) =
    (β_ ((E f).obj M) ((E f).obj N)).hom
      (δ (E f) M N ((1 : S) ⊗ₜ[R,f] z))
  induction z using TensorProduct.inductionOn with
  | zero => simp only [TensorProduct.tmul_zero, map_zero]
  | tmul m n =>
      rw [ModuleCat.ExtendScalars.map_tmul]
      change δ (E f) N M ((1 : S) ⊗ₜ[R,f] (n ⊗ₜ[R] m)) =
        (β_ ((E f).obj M) ((E f).obj N)).hom
          (δ (E f) M N ((1 : S) ⊗ₜ[R,f] (m ⊗ₜ[R] n)))
      rw [ModuleCat.extendScalars_δ_tmul, ModuleCat.extendScalars_δ_tmul]
      rfl
  | add z z' hz hz' =>
      simp only [TensorProduct.tmul_add, map_add, hz, hz']

/-- The native monoidal scalar extension is lax braided, with its original native comparisons. -/
def nativeExtensionLaxBraided (f : R →+* S) : (E f).LaxBraided where
  toLaxMonoidal := inferInstance
  braided M N := by
    apply (cancel_mono (δ (E f) N M)).mp
    rw [Category.assoc, nativeExtension_braiding, ← Category.assoc,
      Functor.Monoidal.μ_δ, Category.id_comp, Category.assoc,
      Functor.Monoidal.μ_δ, Category.comp_id]

local instance (f : R →+* S) : (E f).LaxBraided := nativeExtensionLaxBraided f

/-- Arbitrary native scalar extension constructs the actual target module bimonoid functor. -/
def nativeBialgebraFunctor (f : R →+* S) :
    Bimon (ModuleCat.{u} R) ⥤ Bimon (ModuleCat.{u} S) :=
  (Bimon.LocalImage.Supports (E f)).lift (𝟭 _) (fun _ => ⟨inferInstance, inferInstance⟩) ⋙
    Bimon.LocalImage.functor (E f)

/-- Arbitrary native scalar extension constructs the actual target module Hopf functor. -/
def nativeHopfFunctor (f : R →+* S) :
    Hopf (ModuleCat.{u} R) ⥤ Hopf (ModuleCat.{u} S) :=
  (Hopf.LocalImage.Supports (E f)).lift (𝟭 _) (fun _ => ⟨inferInstance, inferInstance⟩) ⋙
    Hopf.LocalImage.functor (E f)

/-- The actual output Hopf carrier is the original native scalar extension. -/
@[simp] theorem nativeHopfFunctor_obj_X (f : R →+* S) (A : Hopf (ModuleCat.{u} R)) :
    ((nativeHopfFunctor f).obj A).X = (E f).obj A.X := rfl

/-- Actual source Hopf maps retain their original native scalar-extension maps. -/
@[simp] theorem nativeHopfFunctor_map_base (f : R →+* S)
    {A B : Hopf (ModuleCat.{u} R)} (g : A ⟶ B) :
    ((nativeHopfFunctor f).map g).hom.hom.hom = (E f).map g.hom.hom.hom := rfl

/-- The target antipode is the actual native scalar extension of the source antipode. -/
@[simp] theorem nativeHopfFunctor_obj_antipode (f : R →+* S) (A : Hopf (ModuleCat.{u} R)) :
    HopfObj.antipode (X := ((nativeHopfFunctor f).obj A).X) =
      (E f).map (HopfObj.antipode (X := A.X)) := rfl

end ModuleCat.ScalarBaseChange
