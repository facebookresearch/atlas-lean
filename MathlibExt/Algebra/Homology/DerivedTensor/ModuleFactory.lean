/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ProjectiveComputation
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy

/-!
# The module tensor factory from native projective resolutions

Native projective resolutions are functorial in the homotopy category. Applying the actual
fixed-coefficient tensor functors and their native left-derived transformations gives a
module tensor bifunctor there. Extension by degree negation and the native derived localization
give a derived-category tensor factory on modules.

This factory uses projective resolutions and their actual lifts. It does not require a global
unbounded K-flat replacement functor. Functoriality is in the homotopy and derived categories;
no strict cochain-valued replacement functor is asserted.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory

universe u

namespace ModuleCat.DerivedTensor

variable (R : Type u) [CommRing R]

/-- Native actual module projective replacements, with their maps represented by projective
lifts modulo homotopy. -/
abbrev moduleProjectiveReplacements : ModuleCat.{u} R ⥤
    HomotopyCategory (ModuleCat.{u} R) (ComplexShape.down ℕ) :=
  projectiveResolutions (ModuleCat.{u} R)

/-- For each module, the actual chosen nonnegative projective-resolution complex. -/
abbrev moduleProjectiveComplex (M : ModuleCat.{u} R) :
    ChainComplex (ModuleCat.{u} R) ℕ := (projectiveResolution M).complex

instance moduleProjectiveComplex_term_projective (M : ModuleCat.{u} R) (n : ℕ) :
    Projective ((moduleProjectiveComplex R M).X n) := inferInstance

/-- The actual chosen projective augmentation, not an isomorphism supplied as an outcome. -/
abbrev moduleProjectiveAugmentation (M : ModuleCat.{u} R) :
    moduleProjectiveComplex R M ⟶ (ChainComplex.single₀ (ModuleCat.{u} R)).obj M :=
  (projectiveResolution M).π

instance moduleProjectiveAugmentation_quasiIso (M : ModuleCat.{u} R) :
    QuasiIso (moduleProjectiveAugmentation R M) := inferInstance

/-- The module replacement has the actual chosen projective complex as its representative. -/
theorem moduleProjectiveReplacements_obj (M : ModuleCat.{u} R) :
    (moduleProjectiveReplacements R).obj M =
      (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.down ℕ)).obj
        (moduleProjectiveComplex R M) := rfl

/-- The native module replacement maps are the classes of the actual native projective lifts. -/
theorem moduleProjectiveReplacements_map {M M' : ModuleCat.{u} R} (f : M ⟶ M') :
    (moduleProjectiveReplacements R).map f =
      (HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.down ℕ)).map
        (ProjectiveResolution.lift f (projectiveResolution M) (projectiveResolution M')) := rfl

/-- Varying the actual coefficient tensor functor, native left derivation gives a functor
into module-to-homotopy-category functors. -/
def coefficientProjectiveDerivedFunctor : ModuleCat.{u} R ⥤
    (ModuleCat.{u} R ⥤ HomotopyCategory (ModuleCat.{u} R) (ComplexShape.down ℕ)) where
  obj N := ((curriedTensor (ModuleCat.{u} R)).flip.obj N).leftDerivedToHomotopyCategory
  map g := NatTrans.leftDerivedToHomotopyCategory ((curriedTensor (ModuleCat.{u} R)).flip.map g)
  map_id N := by rw [Functor.map_id, NatTrans.leftDerivedToHomotopyCategory_id]
  map_comp g h := by rw [Functor.map_comp, NatTrans.leftDerivedToHomotopyCategory_comp]

/-- Derive tensor in the first module argument, retaining all actual coefficient transformations. -/
abbrev moduleTensorHomotopyFactory : ModuleCat.{u} R ⥤ ModuleCat.{u} R ⥤
    HomotopyCategory (ModuleCat.{u} R) (ComplexShape.down ℕ) :=
  Functor.flip (coefficientProjectiveDerivedFunctor R)

variable [HasDerivedCategory (ModuleCat.{u} R)]

/-- Native extension and derived localization send nonnegative homotopy complexes to the
actual derived category, with homological degree i represented by cohomological degree -i. -/
abbrev chainHomotopyToDerived : HomotopyCategory (ModuleCat.{u} R) (ComplexShape.down ℕ) ⥤
    DerivedCategory (ModuleCat.{u} R) :=
  ComplexShape.embeddingDownNat.extendHomotopyFunctor (ModuleCat.{u} R) ⋙ DerivedCategory.Qh

/-- Native extension and localization factor the chain-to-derived functor on actual complexes. -/
def chainHomotopyToDerivedFactors :
    HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.down ℕ) ⋙
        chainHomotopyToDerived R ≅
      ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} R) ⋙ DerivedCategory.Q :=
  Functor.isoWhiskerRight
    (ComplexShape.embeddingDownNat.extendHomotopyFunctorFactors (ModuleCat.{u} R))
    DerivedCategory.Qh ≪≫
  Functor.isoWhiskerLeft (ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} R))
    (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R))

/-- A module derived-tensor factory earned from native projective resolutions. Unlike the
unbounded replacement-data model, its construction needs no global replacement functor. -/
def moduleDerivedTensorFactory : ModuleCat.{u} R ⥤ ModuleCat.{u} R ⥤
    DerivedCategory (ModuleCat.{u} R) where
  obj M := (moduleTensorHomotopyFactory R).obj M ⋙ chainHomotopyToDerived R
  map f := whiskerRight ((moduleTensorHomotopyFactory R).map f) (chainHomotopyToDerived R)
  map_id M := by simp
  map_comp f g := by simp [Functor.map_comp]

/-- A supplied actual projective resolution computes all coefficient homotopy values naturally. -/
def moduleTensorProjectiveHomotopyIso {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    (moduleTensorHomotopyFactory R).obj M ≅
      coefficientComplexFamily (ComplexShape.down ℕ) Q.complex ⋙
        HomotopyCategory.quotient (ModuleCat.{u} R) (ComplexShape.down ℕ) :=
  NatIso.ofComponents
    (fun N => Q.isoLeftDerivedToHomotopyCategoryObj ((curriedTensor (ModuleCat.{u} R)).flip.obj N))
    (fun {N N'} g => by
      change (NatTrans.leftDerivedToHomotopyCategory
          ((curriedTensor (ModuleCat.{u} R)).flip.map g)).app M ≫
        (Q.isoLeftDerivedToHomotopyCategoryObj
          ((curriedTensor (ModuleCat.{u} R)).flip.obj N')).hom = _
      rw [ProjectiveResolution.leftDerivedToHomotopyCategory_app_eq
        ((curriedTensor (ModuleCat.{u} R)).flip.map g) Q]
      simp only [CategoryTheory.Category.assoc, Iso.inv_hom_id, CategoryTheory.Category.comp_id])

/-- The actual projective resolution computes the full module tensor factory in the derived
category, with native coefficientwise tensor followed by extension and localization. -/
def moduleTensorProjectiveComputationIso {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    (moduleDerivedTensorFactory R).obj M ≅
      coefficientComplexFamily (ComplexShape.down ℕ) Q.complex ⋙
        ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} R) ⋙ DerivedCategory.Q :=
  Functor.isoWhiskerRight (moduleTensorProjectiveHomotopyIso R Q) (chainHomotopyToDerived R) ≪≫
    Functor.isoWhiskerLeft (coefficientComplexFamily (ComplexShape.down ℕ) Q.complex)
      (chainHomotopyToDerivedFactors R)

end ModuleCat.DerivedTensor
