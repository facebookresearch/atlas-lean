/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.GradedObject.KoszulBraiding
public import MathlibExt.Algebra.Homology.KoszulTensorBraiding
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Algebra.Homology.Monoidal

/-!
# The native chain Koszul interchange as a scoped braiding

The existing signed chain interchange is sent to the existing graded
Koszul swap by the native faithful monoidal forgetful functor. The
faithful braiding constructor therefore earns its hexagons without a
second chain tensor construction. The existing signed involution earns
symmetry.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ModuleCat.UniverseTensor

universe u v

namespace HomologicalComplex.Koszul

variable {R : Type u} [CommRing R]
local notation "MC" => ModuleCat.{max u v} R
local notation "Ch" => ChainComplex MC ℕ
local notation "Gr" => GradedObject ℕ MC

local instance : HasFiniteBiproducts MC := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MC :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, v} (R := R)
local instance : BraidedCategory Gr := GradedObject.Koszul.braidedCategory

local instance forget_monoidal : (forget MC (ComplexShape.down ℕ)).Monoidal :=
  Monoidal.fromInducedMonoidal (forget MC (ComplexShape.down ℕ))
    (HomologicalComplex.Monoidal.inducingFunctorData MC (ComplexShape.down ℕ))

/-- The native forgetful functor preserves the already defined signed chain interchange. -/
theorem forget_map_koszul (K L : Ch) :
    (forget MC (ComplexShape.down ℕ)).map (koszulTensorBraidingIso K L).hom =
      (GradedHomology.koszulSwap K.X L.X).hom := by
  funext n
  apply GradedObject.Monoidal.tensorObj_ext
  intro p q h
  change ιTensorObj K L p q n h ≫ (koszulTensorBraidingIso K L).hom.f n =
    GradedObject.Monoidal.ιTensorObj K.X L.X p q n h ≫ GradedHomology.koszulSwapHom K.X L.X n
  rw [ιTensorObj_koszulTensorBraidingIso_hom, GradedHomology.ι_koszulSwapHom,
    ComplexShape.σ_down_ℕ, Units.smul_def]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, GradedHomology.sign]

/-- The scoped chain braiding reuses the existing signed chain tensor isomorphism. -/
scoped instance braidedCategory : BraidedCategory Ch :=
  BraidedCategory.ofFaithful (forget MC (ComplexShape.down ℕ))
    (fun K L => koszulTensorBraidingIso K L) (fun K L => by
      change (𝟙 (K.X ⊗ L.X)) ≫
        (forget MC (ComplexShape.down ℕ)).map (koszulTensorBraidingIso K L).hom =
        (GradedHomology.koszulSwap K.X L.X).hom ≫ 𝟙 (L.X ⊗ K.X)
      simpa only [Category.id_comp, Category.comp_id] using forget_map_koszul K L)

attribute [local instance] braidedCategory

/-- The scoped chain braiding is symmetric by the existing signed-interchange involution. -/
scoped instance symmetricCategory : SymmetricCategory Ch where
  symmetry K L := koszulTensorBraidingIso_hom_hom K L

/-- The scoped braiding has the original native signed interchange map. -/
@[simp] theorem braiding_hom (K L : Ch) :
    (β_ K L).hom = (koszulTensorBraidingIso K L).hom := rfl

end HomologicalComplex.Koszul
