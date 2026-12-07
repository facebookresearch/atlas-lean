/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomologyBialgebra.ScalarTowerCoherence

/-!
# Naturality of actual two-step scalar-extension Hopf diagrams

Original native Hopf maps give actual native homology maps after
both scalar extensions. The successive comparisons identify these
maps with twice-extended original homology maps. Thus the unit,
counit, coproduct, multiplication and convolution diagrams are
natural. Direct and successive actual maps agree under balanced
scalar cancellation.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped ModuleCat.UniverseTensor
open scoped CategoryTheory.GradedObject.Koszul HomologicalComplex.Koszul

universe u v w x

namespace HomologicalComplex.HomologyBialgebra.ProjectiveFlat.TowerDiagrams

variable {R : Type u} {S : Type v} {T : Type w}
  [CommRing R] [CommRing S] [CommRing T]
local notation "MR" => ModuleCat.{max u v w x} R
local notation "E" => ModuleCat.extendScalars

local instance : HasFiniteBiproducts MR := CategoryTheory.Abelian.hasFiniteBiproducts
local instance : MonoidalClosed MR :=
  ModuleCat.UniverseScalarRestriction.monoidalClosed.{u, max v w x} (R := R)

/-- The actual native homology map of an actual source Hopf map after both scalar extensions. -/
def map (f : R →+* S) (g : S →+* T)
    {A B : HopfEligible.{u, max v w x} R} (h : A ⟶ B) (n : ℕ) :
    (extendedComplex f g A).homology n ⟶ (extendedComplex f g B).homology n :=
  homologyMap ((ScalarBaseChange.extension g).map
    ((ScalarBaseChange.extension f).map h.hom.hom.hom.hom)) n

/-- The actual successive map is the comparison conjugate of the original native homology Hopf map. -/
theorem map_eq (f : R →+* S) (g : S →+* T)
    {A B : HopfEligible.{u, max v w x} R} (h : A ⟶ B) (n : ℕ) :
    map f g h n = (comparison f g A n).hom ≫
      (E g).map ((E f).map (((homologyHopfFunctor R).map h).hom.hom.hom n)) ≫
        (comparison f g B n).inv := by
  rw [homologyHopfFunctor_map_base]
  exact (ScalarBaseChange.successiveHomologyMap_homologyMap f g A.obj.X
    (ScalarDiagrams.source_terms_flat A) A.property.2 B.obj.X
    (ScalarDiagrams.source_terms_flat B) B.property.2 h.hom.hom.hom.hom n).symm

/-- The actual direct and successive homology maps agree under the original balanced complex comparison. -/
@[reassoc]
theorem map_direct (f : R →+* S) (g : S →+* T)
    {A B : HopfEligible.{u, max v w x} R} (h : A ⟶ B) (n : ℕ) :
    ScalarDiagrams.map (g.comp f) h n ≫ directComparison f g B n =
      directComparison f g A n ≫ map f g h n := by
  have q := congrArg (fun k => homologyMap k n)
    (ScalarBaseChange.extensionCompComplexIso_naturality f g h.hom.hom.hom.hom)
  simpa only [homologyMap_comp] using q

/-- Actual successive homology maps preserve the actual twice-extended original unit. -/
@[reassoc]
theorem one_map (f : R →+* S) (g : S →+* T)
    {A B : HopfEligible.{u, max v w x} R} (h : A ⟶ B) (n : ℕ) :
    one f g A n ≫ map f g h n = one f g B n := by
  have q := congrFun
    (IsMonHom.one_hom ((homologyHopfFunctor R).map h).hom.hom.hom) n
  simp only [one, map_eq, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, q]

/-- Actual successive homology maps preserve the actual twice-extended counit. -/
@[reassoc]
theorem map_counit (f : R →+* S) (g : S →+* T)
    {A B : HopfEligible.{u, max v w x} R} (h : A ⟶ B) (n : ℕ) :
    map f g h n ≫ counit f g B n = counit f g A n := by
  have q := congrFun
    (IsComonHom.hom_counit ((homologyHopfFunctor R).map h).hom.hom.hom) n
  simp only [counit, map_eq, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, q]

/-- Actual successive homology maps preserve the native multiplication tensor diagram. -/
@[reassoc]
theorem mul_map (f : R →+* S) (g : S →+* T)
    {A B : HopfEligible.{u, max v w x} R} (h : A ⟶ B) (n : ℕ) :
    mul f g A n ≫ map f g h n =
      (E g).map ((E f).map ((((homologyHopfFunctor R).map h).hom.hom.hom ⊗ₘ
        ((homologyHopfFunctor R).map h).hom.hom.hom) n)) ≫ mul f g B n := by
  have q := congrFun
    (IsMonHom.mul_hom ((homologyHopfFunctor R).map h).hom.hom.hom) n
  simp only [mul, map_eq, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, q]

/-- Actual successive homology maps preserve the native coproduct tensor diagram. -/
@[reassoc]
theorem map_comul (f : R →+* S) (g : S →+* T)
    {A B : HopfEligible.{u, max v w x} R} (h : A ⟶ B) (n : ℕ) :
    map f g h n ≫ comul f g B n =
      comul f g A n ≫
        (E g).map ((E f).map ((((homologyHopfFunctor R).map h).hom.hom.hom ⊗ₘ
          ((homologyHopfFunctor R).map h).hom.hom.hom) n)) := by
  have q := congrFun
    (IsComonHom.hom_comul ((homologyHopfFunctor R).map h).hom.hom.hom) n
  simp only [comul, map_eq, Category.assoc, Iso.inv_hom_id_assoc, ← Functor.map_comp, q]

/-- The actual counit-unit endomorphism is natural under the actual twice-extended homology map. -/
@[reassoc]
theorem unitCounit_map (f : R →+* S) (g : S →+* T)
    {A B : HopfEligible.{u, max v w x} R} (h : A ⟶ B) (n : ℕ) :
    unitCounit f g A n ≫ map f g h n = map f g h n ≫ unitCounit f g B n := by
  rw [unitCounit, unitCounit, Category.assoc, one_map, ← Category.assoc, map_counit]

/-- Actual successive left convolution paths commute with actual source Hopf maps. -/
@[reassoc]
theorem leftConvolution_map (f : R →+* S) (g : S →+* T)
    {A B : HopfEligible.{u, max v w x} R} (h : A ⟶ B) (n : ℕ) :
    leftConvolution f g A n ≫ map f g h n = map f g h n ≫ leftConvolution f g B n := by
  rw [leftConvolution_eq_unitCounit, leftConvolution_eq_unitCounit]
  exact unitCounit_map f g h n

/-- Actual successive right convolution paths commute with the same native source Hopf maps. -/
@[reassoc]
theorem rightConvolution_map (f : R →+* S) (g : S →+* T)
    {A B : HopfEligible.{u, max v w x} R} (h : A ⟶ B) (n : ℕ) :
    rightConvolution f g A n ≫ map f g h n = map f g h n ≫ rightConvolution f g B n := by
  rw [rightConvolution_eq_unitCounit, rightConvolution_eq_unitCounit]
  exact unitCounit_map f g h n

end HomologicalComplex.HomologyBialgebra.ProjectiveFlat.TowerDiagrams
