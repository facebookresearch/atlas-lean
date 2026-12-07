/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyBialgebra.ScalarHomologyDiagrams

/-!
# Naturality of scalar-extension homology Hopf diagrams

Every actual native source Hopf map gives the actual native homology
map of its scalar extension. The canonical comparison proves that
this map commutes with the constructed multiplication, coproduct,
unit, counit and antipode diagrams. The counit-unit projection and
both convolution diagrams are natural for these same actual maps.

The only source object properties are actual projective terms and
flat native homology. Output compatibility is proved using the
received native homology Hopf functor and the earned comparison.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ModuleCat.UniverseTensor
open scoped CategoryTheory.GradedObject.Koszul HomologicalComplex.Koszul

universe u v w

namespace HomologicalComplex.HomologyBialgebra.ProjectiveFlat.ScalarDiagrams

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
local notation "MR" => ModuleCat.{max u v w} R
local notation "E" => ModuleCat.extendScalars.{u, v, max u v w}

local instance : HasFiniteBiproducts MR := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MR :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, max v w} (R := R)

/-- The actual extended native homology map of an actual source Hopf map. -/
def map (f : R →+* S) {A B : HopfEligible.{u, max v w} R} (g : A ⟶ B) (n : ℕ) :
    (extendedComplex f A).homology n ⟶ (extendedComplex f B).homology n :=
  homologyMap ((ScalarBaseChange.extension f).map g.hom.hom.hom.hom) n

/-- Its actual comparison square is the native scalar extension of the original homology Hopf map. -/
@[reassoc]
theorem map_comp_comparison (f : R →+* S) {A B : HopfEligible.{u, max v w} R}
    (g : A ⟶ B) (n : ℕ) :
    map f g n ≫ (comparison f B n).hom =
      (comparison f A n).hom ≫
        (E f).map (((homologyHopfFunctor R).map g).hom.hom.hom n) := by
  rw [homologyHopfFunctor_map_base]
  exact ScalarBaseChange.scalarExtensionHomologyIso_naturality f
    (source_terms_flat A) A.property.2 (source_terms_flat B) B.property.2
    g.hom.hom.hom.hom n

/-- The actual map is the canonical comparison conjugate, including both earned inverses. -/
theorem map_eq (f : R →+* S) {A B : HopfEligible.{u, max v w} R}
    (g : A ⟶ B) (n : ℕ) :
    map f g n = (comparison f A n).hom ≫
      (E f).map (((homologyHopfFunctor R).map g).hom.hom.hom n) ≫
        (comparison f B n).inv := by
  apply (cancel_mono (comparison f B n).hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact map_comp_comparison f g n

/-- Actual Hopf maps preserve the scalar-extended unit diagram. -/
@[reassoc]
theorem one_map (f : R →+* S) {A B : HopfEligible.{u, max v w} R}
    (g : A ⟶ B) (n : ℕ) :
    one f A n ≫ map f g n = one f B n := by
  have h := congrFun
    (IsMonHom.one_hom ((homologyHopfFunctor R).map g).hom.hom.hom) n
  simp only [one, map_eq, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, h]

/-- Actual Hopf maps preserve the scalar-extended counit diagram. -/
@[reassoc]
theorem map_counit (f : R →+* S) {A B : HopfEligible.{u, max v w} R}
    (g : A ⟶ B) (n : ℕ) :
    map f g n ≫ counit f B n = counit f A n := by
  have h := congrFun
    (IsComonHom.hom_counit ((homologyHopfFunctor R).map g).hom.hom.hom) n
  simp only [counit, map_eq, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, h]

/-- Actual Hopf maps preserve multiplication through the actual extended original tensor map. -/
@[reassoc]
theorem mul_map (f : R →+* S) {A B : HopfEligible.{u, max v w} R}
    (g : A ⟶ B) (n : ℕ) :
    mul f A n ≫ map f g n =
      (E f).map ((((homologyHopfFunctor R).map g).hom.hom.hom ⊗ₘ
        ((homologyHopfFunctor R).map g).hom.hom.hom) n) ≫ mul f B n := by
  have h := congrFun
    (IsMonHom.mul_hom ((homologyHopfFunctor R).map g).hom.hom.hom) n
  simp only [mul, map_eq, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, h]

/-- Actual Hopf maps preserve the coproduct through the same actual tensor map. -/
@[reassoc]
theorem map_comul (f : R →+* S) {A B : HopfEligible.{u, max v w} R}
    (g : A ⟶ B) (n : ℕ) :
    map f g n ≫ comul f B n =
      comul f A n ≫
        (E f).map ((((homologyHopfFunctor R).map g).hom.hom.hom ⊗ₘ
          ((homologyHopfFunctor R).map g).hom.hom.hom) n) := by
  have h := congrFun
    (IsComonHom.hom_comul ((homologyHopfFunctor R).map g).hom.hom.hom) n
  simp only [comul, map_eq, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, h]

/-- Actual scalar-extended native homology maps commute with the actual extended antipodes. -/
@[reassoc]
theorem map_antipode (f : R →+* S) {A B : HopfEligible.{u, max v w} R}
    (g : A ⟶ B) (n : ℕ) :
    map f g n ≫ antipode f B n = antipode f A n ≫ map f g n := by
  have h := congrFun (homologyHopfFunctor_map_antipode R g) n
  have q := congrArg (fun h => (comparison f A n).hom ≫
    (E f).map h ≫ (comparison f B n).inv) h
  simpa only [map_eq, antipode_eq, Category.assoc, Iso.inv_hom_id_assoc,
    Functor.map_comp, homologyHopfFunctor_map_base] using q

/-- The actual counit-unit projection is natural under the actual extended native homology map. -/
@[reassoc]
theorem unitCounit_map (f : R →+* S) {A B : HopfEligible.{u, max v w} R}
    (g : A ⟶ B) (n : ℕ) :
    unitCounit f A n ≫ map f g n = map f g n ≫ unitCounit f B n := by
  rw [unitCounit, unitCounit, Category.assoc, one_map, ← Category.assoc, map_counit]

/-- The actual left convolution diagram is natural for actual source Hopf maps. -/
@[reassoc]
theorem leftConvolution_map (f : R →+* S) {A B : HopfEligible.{u, max v w} R}
    (g : A ⟶ B) (n : ℕ) :
    leftConvolution f A n ≫ map f g n = map f g n ≫ leftConvolution f B n := by
  rw [leftConvolution_eq_unitCounit, leftConvolution_eq_unitCounit]
  exact unitCounit_map f g n

/-- The actual right convolution diagram is natural for the same native source maps. -/
@[reassoc]
theorem rightConvolution_map (f : R →+* S) {A B : HopfEligible.{u, max v w} R}
    (g : A ⟶ B) (n : ℕ) :
    rightConvolution f A n ≫ map f g n = map f g n ≫ rightConvolution f B n := by
  rw [rightConvolution_eq_unitCounit, rightConvolution_eq_unitCounit]
  exact unitCounit_map f g n

end HomologicalComplex.HomologyBialgebra.ProjectiveFlat.ScalarDiagrams
