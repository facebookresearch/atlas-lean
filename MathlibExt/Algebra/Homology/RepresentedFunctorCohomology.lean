/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.RepresentableCochainCoefficient
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Cohomology of an additively represented functor

An actual natural representation `Hom(Z, -) ≅ Γ` gives a natural identification
between the homology of `Γ(K)` and single-source Hom-complex classes, for every
unbounded integer cochain complex `K`. Compatible morphisms of representations
give commuting squares even when the generator map is not invertible.

For an additive right adjoint to a functor from abelian groups, the representation
is constructed from the supplied adjunction and the native free generator
`ULift ℤ`. Its forward map is evaluation of the adjunction unit at `1`, followed
by the image of the given morphism. No homology comparison is supplied as data.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace CategoryTheory.DerivedCoyoneda

open CochainComplex HomComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Homology of an actually represented additive functor is the native
single-source class functor. -/
def representedCohomologyNatIso (Z : C) (Γ : C ⥤ AddCommGrpCat.{v}) [Γ.Additive]
    (ρ : preadditiveCoyoneda.obj (op Z) ≅ Γ) (n : ℤ) :
    Γ.mapHomologicalComplex (.up ℤ) ⋙
        HomologicalComplex.homologyFunctor AddCommGrpCat (.up ℤ) n ≅
      singleCohomologyClassFunctor Z n :=
  Functor.isoWhiskerRight (ρ.mapHomologicalComplex (.up ℤ)).symm
      (HomologicalComplex.homologyFunctor AddCommGrpCat (.up ℤ) n) ≪≫
    singleCohomologyNatIso Z n

/-- The component of the represented-functor chart is computed by the inverse
of the actual representation on complexes and the single-source chart. -/
theorem representedCohomologyNatIso_hom_app (Z : C)
    (Γ : C ⥤ AddCommGrpCat.{v}) [Γ.Additive]
    (ρ : preadditiveCoyoneda.obj (op Z) ≅ Γ) (n : ℤ) (K : CochainComplex C ℤ) :
    (representedCohomologyNatIso Z Γ ρ n).hom.app K =
      HomologicalComplex.homologyMap ((ρ.mapHomologicalComplex (.up ℤ)).inv.app K) n ≫
        (singleCohomologyIso Z K n).hom := rfl

/-- A closed morphism gives a cohomology class of the represented functor by
applying the actual representation to its represented-cochain class. -/
def representedFunctorCycleClass (Z : C) (Γ : C ⥤ AddCommGrpCat.{v}) [Γ.Additive]
    (ρ : preadditiveCoyoneda.obj (op Z) ≅ Γ) (K : CochainComplex C ℤ) (n : ℤ)
    (a : Z ⟶ K.X n) (ha : a ≫ K.d n (n + 1) = 0) :
    ((Γ.mapHomologicalComplex (.up ℤ)).obj K).homology n :=
  HomologicalComplex.homologyMap ((ρ.mapHomologicalComplex (.up ℤ)).hom.app K) n
    (representedCycleClass Z K n a ha)

/-- The represented-functor class reader returns the original native cocycle. -/
@[simp]
theorem representedFunctorCycleClass_read (Z : C)
    (Γ : C ⥤ AddCommGrpCat.{v}) [Γ.Additive]
    (ρ : preadditiveCoyoneda.obj (op Z) ≅ Γ) (K : CochainComplex C ℤ) (n : ℤ)
    (a : Z ⟶ K.X n) (ha : a ≫ K.d n (n + 1) = 0) :
    (representedCohomologyNatIso Z Γ ρ n).hom.app K
        (representedFunctorCycleClass Z Γ ρ K n a ha) =
      CohomologyClass.mk (Cocycle.fromSingleMk a (zero_add n) (n + 1) rfl ha) := by
  change (singleCohomologyIso Z K n).hom
      (HomologicalComplex.homologyMap ((ρ.mapHomologicalComplex (.up ℤ)).inv.app K) n
        (HomologicalComplex.homologyMap ((ρ.mapHomologicalComplex (.up ℤ)).hom.app K) n
          (representedCycleClass Z K n a ha))) = _
  rw [← AddCommGrpCat.comp_apply, ← HomologicalComplex.homologyMap_comp]
  simp only [Iso.hom_inv_id_app, HomologicalComplex.homologyMap_id,
    AddCommGrpCat.id_apply, representedCycleClass_read]

/-- A compatible morphism of actual representations gives the original
contravariant generator map on classes. The transformation need not be invertible. -/
theorem representedCohomologyNatIso_morphism
    {Z Z' : C} (f : Z' ⟶ Z) (Γ Γ' : C ⥤ AddCommGrpCat.{v})
    [Γ.Additive] [Γ'.Additive]
    (ρ : preadditiveCoyoneda.obj (op Z) ≅ Γ)
    (ρ' : preadditiveCoyoneda.obj (op Z') ≅ Γ') (η : Γ ⟶ Γ')
    (hη : ρ.hom ≫ η = preadditiveCoyoneda.map f.op ≫ ρ'.hom) (n : ℤ) :
    Functor.whiskerRight (η.mapHomologicalComplex (.up ℤ))
        (HomologicalComplex.homologyFunctor AddCommGrpCat (.up ℤ) n) ≫
        (representedCohomologyNatIso Z' Γ' ρ' n).hom =
      (representedCohomologyNatIso Z Γ ρ n).hom ≫
        singleCohomologyClassPrecomp f n := by
  apply NatTrans.ext
  intro K
  let a := (HomologicalComplex.homologyFunctor AddCommGrpCat (.up ℤ) n).mapIso
    ((ρ.mapHomologicalComplex (.up ℤ)).app K)
  let b := (HomologicalComplex.homologyFunctor AddCommGrpCat (.up ℤ) n).mapIso
    ((ρ'.mapHomologicalComplex (.up ℤ)).app K)
  apply (cancel_epi a.hom).1
  change a.hom ≫ HomologicalComplex.homologyMap
      ((η.mapHomologicalComplex (.up ℤ)).app K) n ≫ b.inv ≫
        (singleCohomologyIso Z' K n).hom =
    a.hom ≫ a.inv ≫ (singleCohomologyIso Z K n).hom ≫
      (singleCohomologyClassPrecomp f n).app K
  have hc := congrArg (fun α => (α.mapHomologicalComplex (.up ℤ)).app K) hη
  simp only [NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app] at hc
  have hh := congrArg (fun g => HomologicalComplex.homologyMap g n) hc
  simp only [HomologicalComplex.homologyMap_comp] at hh
  have hh' : a.hom ≫ HomologicalComplex.homologyMap
      ((η.mapHomologicalComplex (.up ℤ)).app K) n =
    HomologicalComplex.homologyMap
      (((preadditiveCoyoneda.map f.op).mapHomologicalComplex (.up ℤ)).app K) n ≫ b.hom := hh
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc a.hom, hh']
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact singleCohomologyIso_generator f K n

/-- An additive right adjoint is represented by the image of the native free
abelian-group generator under its supplied left adjoint. -/
def adjunctionRepresentedIso
    (L : AddCommGrpCat.{v} ⥤ C) (Γ : C ⥤ AddCommGrpCat.{v}) [Γ.Additive]
    (adj : L ⊣ Γ) :
    preadditiveCoyoneda.obj (op (L.obj (AddCommGrpCat.of (ULift.{v} ℤ)))) ≅ Γ := by
  letI : L.Additive := adj.left_adjoint_additive
  exact NatIso.ofComponents
    (fun X => ((adj.homAddEquiv (AddCommGrpCat.of (ULift.{v} ℤ)) X).trans
      (AddCommGrpCat.uliftZMultiplesAddEquiv (Γ.obj X))).toAddCommGrpIso)
    (fun {X Y} g => by
      ext f
      change (adj.homEquiv (AddCommGrpCat.of (ULift.{v} ℤ)) Y (f ≫ g)) (ULift.up 1) =
        (Γ.map g) ((adj.homEquiv (AddCommGrpCat.of (ULift.{v} ℤ)) X f) (ULift.up 1))
      exact ConcreteCategory.congr_hom (adj.homEquiv_naturality_right f g) (ULift.up 1))

/-- The representation from an adjunction evaluates the actual unit at `1`
and then applies the image of the given morphism. -/
theorem adjunctionRepresentedIso_apply
    (L : AddCommGrpCat.{v} ⥤ C) (Γ : C ⥤ AddCommGrpCat.{v}) [Γ.Additive]
    (adj : L ⊣ Γ) (X : C)
    (f : L.obj (AddCommGrpCat.of (ULift.{v} ℤ)) ⟶ X) :
    (adjunctionRepresentedIso L Γ adj).hom.app X f =
      (Γ.map f) ((adj.unit.app (AddCommGrpCat.of (ULift.{v} ℤ))) (ULift.up 1)) := by
  change (adj.homEquiv (AddCommGrpCat.of (ULift.{v} ℤ)) X f) (ULift.up 1) = _
  rw [adj.homEquiv_apply]

/-- The homology of an additive right adjoint on an unbounded complex is read
by native classes from the image of the free integer generator. -/
def adjunctionCohomologyNatIso
    (L : AddCommGrpCat.{v} ⥤ C) (Γ : C ⥤ AddCommGrpCat.{v}) [Γ.Additive]
    (adj : L ⊣ Γ) (n : ℤ) :
    Γ.mapHomologicalComplex (.up ℤ) ⋙
        HomologicalComplex.homologyFunctor AddCommGrpCat (.up ℤ) n ≅
      singleCohomologyClassFunctor (L.obj (AddCommGrpCat.of (ULift.{v} ℤ))) n :=
  representedCohomologyNatIso _ Γ (adjunctionRepresentedIso L Γ adj) n

end CategoryTheory.DerivedCoyoneda
