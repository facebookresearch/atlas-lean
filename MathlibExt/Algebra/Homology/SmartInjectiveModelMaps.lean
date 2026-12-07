/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.SmartInjectiveModel
public import MathlibExt.Algebra.Homology.KInjectiveMonoLift
public import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Actual model maps, literal augmentation squares and homotopy functoriality

The earned mono quasi-isomorphism I→J(I) allows a literal cochain lift of
f : I→I' into J(I'). Native K-injectivity and injective degree extensions
correct the initial homotopy lift. Thus each chosen model map has a literal
augmentation square. Choices agree up to native homotopy, and their identity
and composition equations hold in the native homotopy category.

The resulting homotopy-model functor inverts quasi-isomorphisms and descends
through actual native derived localization. A strict cochain model functor
is not inferred from these homotopy composition equations.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.SmartInjectiveModelMaps

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C] [HasDerivedCategory C]

local instance unit_quasiIso (I : CochainComplex C ℤ) : QuasiIso (SmartInjectiveModel.unit I) :=
  SmartInjectiveModel.unit_quasiIso I
local instance unit_mono (I : CochainComplex C ℤ) : Mono (SmartInjectiveModel.unit I) :=
  SmartInjectiveModel.unit_mono I

def map {I J : CochainComplex C ℤ} (f : I ⟶ J) : SmartInjectiveModel.model I ⟶ SmartInjectiveModel.model J :=
  (KInjectiveMonoLift.exists_lift (SmartInjectiveModel.unit I) (f ≫ SmartInjectiveModel.unit J)).choose

/-- The actual chosen cochain lift commutes with the actual units literally. -/
@[reassoc]
theorem map_comm {I J : CochainComplex C ℤ} (f : I ⟶ J) :
    SmartInjectiveModel.unit I ≫ map f = f ≫ SmartInjectiveModel.unit J :=
  (KInjectiveMonoLift.exists_lift (SmartInjectiveModel.unit I) (f ≫ SmartInjectiveModel.unit J)).choose_spec

def homotopy_id (I : CochainComplex C ℤ) : Homotopy (map (𝟙 I)) (𝟙 (SmartInjectiveModel.model I)) :=
  KInjectiveMonoLift.homotopy_of_precomp (SmartInjectiveModel.unit I) _ _
    (Homotopy.ofEq (by simp only [map_comm, Category.id_comp, Category.comp_id]))

def homotopy_comp {I J K : CochainComplex C ℤ} (f : I ⟶ J) (g : J ⟶ K) :
    Homotopy (map (f ≫ g)) (map f ≫ map g) :=
  KInjectiveMonoLift.homotopy_of_precomp (SmartInjectiveModel.unit I) _ _
    (Homotopy.ofEq (by simp only [Category.assoc, map_comm_assoc, map_comm]))

/-- Any other literal augmentation-compatible cochain lift gives the same homotopy class. -/
def homotopy_of_lift {I J : CochainComplex C ℤ} (f : I ⟶ J)
    (u : SmartInjectiveModel.model I ⟶ SmartInjectiveModel.model J)
    (hu : SmartInjectiveModel.unit I ≫ u = f ≫ SmartInjectiveModel.unit J) : Homotopy (map f) u :=
  KInjectiveMonoLift.homotopy_of_precomp (SmartInjectiveModel.unit I) _ _
    (Homotopy.ofEq ((map_comm f).trans hu.symm))

theorem map_quasiIso {I J : CochainComplex C ℤ} (f : I ⟶ J) [QuasiIso f] : QuasiIso (map f) := by
  haveI : QuasiIso (f ≫ SmartInjectiveModel.unit J) := inferInstance
  exact KInjectiveMonoLift.quasiIso_of_lift (SmartInjectiveModel.unit I)
    (f ≫ SmartInjectiveModel.unit J) (map f) (map_comm f)

/-- Exact functoriality holds after passing to native homotopy classes. -/
def functor : CochainComplex C ℤ ⥤ HomotopyCategory C (ComplexShape.up ℤ) where
  obj I := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj (SmartInjectiveModel.model I)
  map f := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (map f)
  map_id I := by
    simpa only [Functor.map_id] using HomotopyCategory.eq_of_homotopy _ _ (homotopy_id I)
  map_comp f g := by
    simpa only [Functor.map_comp] using HomotopyCategory.eq_of_homotopy _ _ (homotopy_comp f g)

/-- The actual units give a native homotopy-category natural transformation. -/
def unit : HomotopyCategory.quotient C (ComplexShape.up ℤ) ⟶ functor (C := C) where
  app I := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (SmartInjectiveModel.unit I)
  naturality {I J} f := by
    change (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map f ≫
        (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (SmartInjectiveModel.unit J) =
      (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (SmartInjectiveModel.unit I) ≫
        (HomotopyCategory.quotient C (ComplexShape.up ℤ)).map (map f)
    rw [← Functor.map_comp, ← Functor.map_comp, map_comm]

theorem functor_inverts :
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).IsInvertedBy (functor (C := C)) := by
  intro I J f hf
  haveI : QuasiIso f := hf
  have he := (CochainComplex.IsKInjective.quasiIso_iff (map f)).mp (map_quasiIso f)
  exact (HomologicalComplex.isIso_quotient_map_iff_homotopyEquivalences (map f)).mpr he

/-- The actual homotopy-model functor descends by native derived localization. -/
def derivedFunctor : DerivedCategory C ⥤ HomotopyCategory C (ComplexShape.up ℤ) :=
  Localization.lift (functor (C := C)) (functor_inverts (C := C)) DerivedCategory.Q

def derivedFactor : DerivedCategory.Q ⋙ derivedFunctor (C := C) ≅ functor (C := C) :=
  Localization.Lifting.iso DerivedCategory.Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (functor (C := C)) (derivedFunctor (C := C))

end CochainComplex.SmartInjectiveModelMaps
