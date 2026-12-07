/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.BaseChange.BalancedModule
public import MathlibExt.Algebra.Homology.TotalComplexMap

/-!
# The coefficient projection formula for arbitrary tensor totals

The module-level balanced tensor comparison defines an actual bicomplex isomorphism.
Exact scalar restriction preserves every total-fiber coproduct, including the infinite
fibers of unbounded integer complexes. The existing map-total comparison then gives the
actual cochain projection formula. Native total signs and differential maps are retained.
No coefficient support or target-scalar flatness assumption is used.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor.BaseChange

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Native scalar extension specialized to a common scalar/coefficient universe. -/
abbrev extension (f : R →+* S) : Complex R ⥤ Complex S :=
  extendComplexFunctor.{u, u, 0} f

/-- Native exact scalar restriction specialized to that common universe. -/
abbrev restriction (f : R →+* S) : Complex S ⥤ Complex R :=
  restrictComplexFunctor.{u, u, 0} f

/-- The existing native tensor bicomplex for two actual integer cochain complexes. -/
abbrev tensorBicomplex {A : Type u} [CommRing A] (P L : Complex A) :
    HomologicalComplex₂ (ModuleCat.{u} A) (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  (((curriedTensor (ModuleCat.{u} A)).mapBifunctorHomologicalComplex
    (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj P).obj L

/-- Its actual map in both complex arguments. -/
abbrev tensorBicomplexMap {A : Type u} [CommRing A] {P P' L L' : Complex A}
    (p : P ⟶ P') (g : L ⟶ L') : tensorBicomplex P L ⟶ tensorBicomplex P' L' :=
  (((curriedTensor (ModuleCat.{u} A)).mapBifunctorHomologicalComplex
    (ComplexShape.up ℤ) (ComplexShape.up ℤ)).map p).app L ≫
  (((curriedTensor (ModuleCat.{u} A)).mapBifunctorHomologicalComplex
    (ComplexShape.up ℤ) (ComplexShape.up ℤ)).obj P').map g

/-- Balanced module tensor comparison in every actual bicomplex cell. Its naturality
with the original differential maps proves both cochain commutativity conditions. -/
def projectionBicomplexIso (f : R →+* S) (P : Complex R) (L : Complex S) :
    HomologicalComplex₂.mapBicomplex (ModuleCat.restrictScalars f)
        (tensorBicomplex ((extension f).obj P) L) ≅
      tensorBicomplex P ((restriction f).obj L) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i => HomologicalComplex.Hom.isoOfComponents
      (fun j => moduleProjectionIso f (P.X i) (L.X j)) (fun j k _ => by
        simpa only [Functor.map_id, id_tensorHom] using
          (moduleProjectionIso_naturality f (𝟙 (P.X i)) (L.d j k)).symm))
    (fun i k _ => by
      ext j
      simpa only [Functor.map_id, tensorHom_id] using
        (moduleProjectionIso_naturality f (P.d i k) (𝟙 (L.X j))).symm)

/-- The actual balanced bicomplex comparison is natural in arbitrary coefficient maps. -/
theorem projectionBicomplexIso_coefficient_naturality (f : R →+* S) (P : Complex R)
    {L L' : Complex S} (g : L ⟶ L') :
    (HomologicalComplex₂.mapBicomplexFunctor (ModuleCat.restrictScalars f)).map
        (tensorBicomplexMap (𝟙 ((extension f).obj P)) g) ≫
      (projectionBicomplexIso f P L').hom =
    (projectionBicomplexIso f P L).hom ≫
      tensorBicomplexMap (𝟙 P) ((restriction f).map g) := by
  ext i j
  simpa only [Functor.map_id, id_tensorHom] using
    moduleProjectionIso_naturality f (𝟙 (P.X i)) (g.f j)

/-- Restriction of the actual extended tensor total is the original tensor total with
restricted coefficients. Restriction preserves all infinite total coproducts natively. -/
def restrictionTensorIso (f : R →+* S) (P : Complex R) (L : Complex S) :
    (restriction f).obj (((extension f).obj P) ⊗ L) ≅
      P ⊗ (restriction f).obj L :=
  HomologicalComplex₂.mapTotalIso (ModuleCat.restrictScalars f) (ComplexShape.up ℤ)
    (tensorBicomplex ((extension f).obj P) L) ≪≫
  HomologicalComplex₂.total.mapIso (projectionBicomplexIso f P L) (ComplexShape.up ℤ)

/-- Every actual coefficient cochain map commutes with the tensor-total projection formula. -/
theorem restrictionTensorIso_coefficient_naturality (f : R →+* S) (P : Complex R)
    {L L' : Complex S} (g : L ⟶ L') :
    (restriction f).map (((extension f).obj P) ◁ g) ≫ (restrictionTensorIso f P L').hom =
      (restrictionTensorIso f P L).hom ≫ (P ◁ (restriction f).map g) := by
  have ht := HomologicalComplex₂.mapTotalIso_hom_naturality (ModuleCat.restrictScalars f)
    (ComplexShape.up ℤ) (tensorBicomplexMap (𝟙 ((extension f).obj P)) g)
  have hp := congrArg (fun a => HomologicalComplex₂.total.map a (ComplexShape.up ℤ))
    (projectionBicomplexIso_coefficient_naturality f P g)
  simp only [Functor.map_comp] at hp
  change _ ≫ (_ ≫ _) = (_ ≫ _) ≫ _
  rw [← Category.assoc, ht, Category.assoc, ← Category.assoc, hp, Category.assoc]

/-- The actual tensor-total projection formula is a natural isomorphism of full
unbounded coefficient-complex functors. -/
def restrictionTensorNatIso (f : R →+* S) (P : Complex R) :
    tensorTotalLeft ((extension f).obj P) ⋙ restriction f ≅
      restriction f ⋙ tensorTotalLeft P :=
  NatIso.ofComponents (restrictionTensorIso f P)
    (fun {L L'} g => restrictionTensorIso_coefficient_naturality f P g)

/-- The actual bicomplex comparison also respects a fixed-projective-complex map. -/
theorem projectionBicomplexIso_object_naturality (f : R →+* S)
    {P P' : Complex R} (p : P ⟶ P') (L : Complex S) :
    (HomologicalComplex₂.mapBicomplexFunctor (ModuleCat.restrictScalars f)).map
        (tensorBicomplexMap ((extension f).map p) (𝟙 L)) ≫
      (projectionBicomplexIso f P' L).hom =
    (projectionBicomplexIso f P L).hom ≫
      tensorBicomplexMap p (𝟙 ((restriction f).obj L)) := by
  ext i j
  simpa only [Functor.map_id, tensorHom_id] using
    moduleProjectionIso_naturality f (p.f i) (𝟙 (L.X j))

/-- The actual total projection formula respects every map in the fixed source complex. -/
theorem restrictionTensorIso_object_naturality (f : R →+* S)
    {P P' : Complex R} (p : P ⟶ P') (L : Complex S) :
    (restriction f).map ((extension f).map p ▷ L) ≫ (restrictionTensorIso f P' L).hom =
      (restrictionTensorIso f P L).hom ≫ (p ▷ (restriction f).obj L) := by
  have ht := HomologicalComplex₂.mapTotalIso_hom_naturality (ModuleCat.restrictScalars f)
    (ComplexShape.up ℤ) (tensorBicomplexMap ((extension f).map p) (𝟙 L))
  have hp := congrArg (fun a => HomologicalComplex₂.total.map a (ComplexShape.up ℤ))
    (projectionBicomplexIso_object_naturality f p L)
  simp only [Functor.map_comp] at hp
  change _ ≫ (_ ≫ _) = (_ ≫ _) ≫ _
  rw [← Category.assoc, ht, Category.assoc, ← Category.assoc, hp, Category.assoc]

end ModuleCat.DerivedTensor.BaseChange
