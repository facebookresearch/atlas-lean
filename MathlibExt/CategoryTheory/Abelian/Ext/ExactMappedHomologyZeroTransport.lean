/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactMappedHomologyCycleCriteria
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientHomologyZeroCriterion

/-!
# Exact homology zero transport from actual original cycle obstructions

Original boundary reflection makes the actual raw exact homology map injective;
original target-cycle lifting modulo boundaries makes it surjective. These
proved criteria reflect and preserve native module object zero. A nonboundary
original cycle then has an earned nonzero exact class whenever actual boundary
reflection holds. No faithfulness, flatness or target outcome is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC wC uD vD wD uA

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {A : Type uA} [Ring A]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y : C} (r : Retract X Y)
  (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ)

/-- **Actual original boundary reflection preserves nonzero exact homology class images.**
For original `F,S,r,m`, a source cycle outside the original boundary range has a
nonzero exact class image if actual exact cycle images reflect target boundary membership.

Source: earned original source class-zero and exact class-zero boundary criteria.
-/
theorem exactCoefficientHomologyLinearMap_class_nonzero
    (href : ∀ z : coefficientCycles r S m, exactCoefficientCycleLinearMap F r S m z ∈
      coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m →
        z ∈ coefficientBoundaries r S m)
    (z : coefficientCycles r S m) (hz : z ∉ coefficientBoundaries r S m) :
    exactCoefficientHomologyLinearMap F r S m ((coefficientCycleClass r S m).hom z) ≠ 0 := by
  intro h
  exact hz (href z ((exactCoefficientHomologyLinearMap_class_zero_iff F r S m z).mp h))

/-- **Original boundary reflection reflects zero of the actual exact target homology object.**
For original `F,S,r,m`, if exact cycle images reflect target boundaries, zero of
the exact target homology object implies zero of the original source homology object.
No injective homology-comparison hypothesis is supplied.

Source: earned raw exact homology injectivity and native module object-zero criterion.
-/
theorem exactCoefficientHomology_zero_reflect
    (href : ∀ z : coefficientCycles r S m, exactCoefficientCycleLinearMap F r S m z ∈
      coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m →
        z ∈ coefficientBoundaries r S m)
    (h : IsZero ((coefficientHomologyFunctor (r.map F) m).obj
      (S.map (exactCoefficientFunctor F)))) :
    IsZero ((coefficientHomologyFunctor r m).obj S) := by
  have hi := (exactCoefficientHomologyLinearMap_injective_iff F r S m).mpr href
  letI := (ModuleCat.isZero_iff_subsingleton
    (M := (coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)))).mp h
  apply (ModuleCat.isZero_iff_subsingleton (M := (coefficientHomologyFunctor r m).obj S)).mpr
  exact ⟨fun x y => hi (Subsingleton.elim _ _)⟩

/-- **Actual original target-cycle lifting preserves zero of the source homology object.**
For original `F,S,r,m`, if every target cycle lifts modulo the actual target
boundary range, zero source homology implies zero exact target homology.
No surjective homology map outcome is a premise.

Source: earned exact homology surjectivity and native source object-zero criterion.
-/
theorem exactCoefficientHomology_zero_preserve
    (hlift : ∀ z' : coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m,
      ∃ z : coefficientCycles r S m, z' - exactCoefficientCycleLinearMap F r S m z ∈
        coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m)
    (h : IsZero ((coefficientHomologyFunctor r m).obj S)) :
    IsZero ((coefficientHomologyFunctor (r.map F) m).obj
      (S.map (exactCoefficientFunctor F))) := by
  have hs := (exactCoefficientHomologyLinearMap_surjective_iff F r S m).mpr hlift
  letI := (ModuleCat.isZero_iff_subsingleton (M := (coefficientHomologyFunctor r m).obj S)).mp h
  apply (ModuleCat.isZero_iff_subsingleton
    (M := (coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)))).mpr
  refine ⟨fun x y => ?_⟩
  obtain ⟨x', hx'⟩ := hs x
  obtain ⟨y', hy'⟩ := hs y
  exact hx'.symm.trans ((congrArg (exactCoefficientHomologyLinearMap F r S m)
    (Subsingleton.elim x' y')).trans hy')

/-- **Actual cycle reflection and lifting give an original exact homology zero equivalence.**
For original `F,S,r,m`, the two original cycle-boundary conditions yield
\(H_C(S)=0\iff H_D(FS)=0\), with no outcome comparison or global faithfulness assumption.

Source: the earned native original-cycle reflection and lifting arguments.
-/
theorem exactCoefficientHomology_zero_iff
    (href : ∀ z : coefficientCycles r S m, exactCoefficientCycleLinearMap F r S m z ∈
      coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m →
        z ∈ coefficientBoundaries r S m)
    (hlift : ∀ z' : coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m,
      ∃ z : coefficientCycles r S m, z' - exactCoefficientCycleLinearMap F r S m z ∈
        coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m) :
    IsZero ((coefficientHomologyFunctor r m).obj S) ↔
      IsZero ((coefficientHomologyFunctor (r.map F) m).obj
        (S.map (exactCoefficientFunctor F))) :=
  ⟨exactCoefficientHomology_zero_preserve F r S m hlift,
    exactCoefficientHomology_zero_reflect F r S m href⟩

/-- **An actual original target cycle without an exact class lift obstructs surjectivity.**
For original `F,S,r,m`, a target cycle with no source-cycle exact image modulo
target boundaries proves that the actual raw exact homology map is not surjective.

Source: the earned original exact cycle-lifting criterion.
-/
theorem exactCoefficientHomologyLinearMap_not_surjective
    (z' : coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m)
    (hno : ¬ ∃ z : coefficientCycles r S m, z' - exactCoefficientCycleLinearMap F r S m z ∈
      coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m) :
    ¬ Function.Surjective (exactCoefficientHomologyLinearMap F r S m) := by
  intro hs
  exact hno ((exactCoefficientHomologyLinearMap_surjective_iff F r S m).mp hs z')

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
