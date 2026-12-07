/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.AdjointKInjectiveTransport
public import MathlibExt.Algebra.Homology.UnboundedRightDerivedModels

/-!
# Actual right-adjoint maps between injective model categories

The right adjoint of an exact additive left adjoint transports the two
actual model conditions: K-injectivity and injectivity in every degree.
The original coefficient cochain functor therefore gives a functor between
the existing model categories. Model weak equivalences are native homotopy
equivalences and are still weak equivalences after this actual map.

The original native right-derived unit on each model gives the comparison
with the derived coefficient functor. The actual coefficient map and its
derived map are retained in the same natural square. No new model engine is
constructed, and arbitrary original coefficient images are not declared
to be injective models or quasi-isomorphic replacements.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CochainComplex.AdjointInjectiveModels

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [EnoughInjectives D]
  [HasCountableProducts D] [CountableAB4Star D] [HasDerivedCategory D]
  {L : D ⥤ C} {F : C ⥤ D} [L.Additive] [F.Additive]
  (adj : L ⊣ F) [PreservesFiniteLimits L] [PreservesFiniteColimits L]

/-- The actual coefficient image is earned to be an object of the original
model category in the target. -/
def object (I : UnboundedInjectiveModels.Models (C := C)) :
    UnboundedInjectiveModels.Models (C := D) :=
  ⟨(F.mapHomologicalComplex (ComplexShape.up ℤ)).obj I.obj,
    ⟨AdjointKInjectiveTransport.map_isKInjective adj I.obj,
      fun i => AdjointKInjectiveTransport.map_degree_injective adj I.obj i⟩⟩

def functor : UnboundedInjectiveModels.Models (C := C) ⥤ UnboundedInjectiveModels.Models (C := D) where
  obj := object adj
  map f := ObjectProperty.homMk ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom)
  map_id I := by apply ObjectProperty.hom_ext; exact Functor.map_id _ I.obj
  map_comp f g := by apply ObjectProperty.hom_ext; exact Functor.map_comp _ f.hom g.hom

/-- The original model weak maps remain quasi-isomorphisms because their
native homotopy equivalences are preserved by additive coefficients. -/
theorem map_modelW {I J : UnboundedInjectiveModels.Models (C := C)} (f : I ⟶ J)
    (hf : UnboundedInjectiveModels.modelW (C := C) f) :
    UnboundedInjectiveModels.modelW (C := D) ((functor adj).map f) := by
  haveI : QuasiIso f.hom := hf
  have he := (IsKInjective.quasiIso_iff f.hom).mp hf
  exact homotopyEquivalences_le_quasiIso D (ComplexShape.up ℤ) _
    (F.homotopyEquivalences_mapHomologicalComplex_map f.hom he)

def localizer : LocalizerMorphism (UnboundedInjectiveModels.modelW (C := C))
    (UnboundedInjectiveModels.modelW (C := D)) where
  functor := functor adj
  map := map_modelW adj

/-- This is the original native model computation unit, made into its
natural model-category comparison. -/
def realization : functor adj ⋙ UnboundedInjectiveModelLocalization.toDerived (C := D) ≅
    UnboundedInjectiveModelLocalization.toDerived (C := C) ⋙ UnboundedRightDerived.functor F :=
  NatIso.ofComponents (fun I => UnboundedRightDerived.computationIso F I.obj)
    (fun f => (UnboundedRightDerived.unitNat F).naturality f.hom)

@[simp]
theorem realization_hom_app (I : UnboundedInjectiveModels.Models (C := C)) :
    (realization adj).hom.app I = UnboundedRightDerived.unit F I.obj := rfl

@[reassoc]
theorem realization_naturality {I J : UnboundedInjectiveModels.Models (C := C)} (f : I ⟶ J) :
    DerivedCategory.Q.map ((F.mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom) ≫
        (realization adj).hom.app J =
      (realization adj).hom.app I ≫
        (UnboundedRightDerived.functor F).map (DerivedCategory.Q.map f.hom) :=
  (realization adj).hom.naturality f

end CochainComplex.AdjointInjectiveModels
