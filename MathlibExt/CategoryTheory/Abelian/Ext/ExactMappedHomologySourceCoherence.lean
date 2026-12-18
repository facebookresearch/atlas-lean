/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactMappedHomologyComposition
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientHomologySourcePresentation
public import MathlibExt.CategoryTheory.Abelian.Ext.ExactCoefficientSourceComparison

/-!
# Original source-retract coherence of raw exact homology classes

The published source cycle map retains its actual middle-module vector. The
native exact coefficient/source square therefore gives the original cycle
square. Original cycle-class naturality and surjectivity then give the actual
raw exact homology/source comparison square, without a source isomorphism or
expected homology result as input.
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
  {X Y X' Y' : C} {f : X ⟶ X'} {g : Y ⟶ Y'} (a : RetractArrow f g)
  (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ)

/-- **The actual exact cycle map commutes with the original source-retract cycle comparison.**
For original `F,a,S,m`, exact cycle transport after `Z(a)` equals the mapped-source
cycle comparison after exact transport, on actual original cycle vectors.

Source: original source cycle coordinates and published exact coefficient/source linear coherence.
-/
theorem exactCoefficientCycleLinearMap_source
    (z : coefficientCycles a.right S m) :
    exactCoefficientCycleLinearMap F a.left S m ((sourceCoefficientCycleMap a S m).hom z) =
      (sourceCoefficientCycleMap (a.map F) (S.map (exactCoefficientFunctor F)) m).hom
        (exactCoefficientCycleLinearMap F a.right S m z) := by
  apply Subtype.ext
  rw [exactCoefficientCycleLinearMap_val, sourceCoefficientCycleMap_val,
    sourceCoefficientCycleMap_val, exactCoefficientCycleLinearMap_val]
  exact exactCoefficientLinearMap_source F a S.X₂ m z.val

/-- **The actual raw exact homology map commutes with the original source-retract
homology comparison.**
For original `F,a,S,m`, the two actual native source/exact paths agree on every
source homology vector, by original cycle-class representatives.

Source: earned source/exact cycle coherence and native source/exact class naturality.
-/
theorem exactCoefficientHomologyLinearMap_source
    (h : (coefficientHomologyFunctor a.right m).obj S) :
    exactCoefficientHomologyLinearMap F a.left S m
        (((sourceCoefficientHomologyTransformation a m).app S).hom h) =
      ((sourceCoefficientHomologyTransformation (a.map F) m).app
          (S.map (exactCoefficientFunctor F))).hom
        (exactCoefficientHomologyLinearMap F a.right S m h) := by
  obtain ⟨z, rfl⟩ := coefficientCycleClass_surjective a.right S m h
  have hs := congrArg (fun f : ModuleCat.of A (coefficientCycles a.right S m) ⟶
    (coefficientHomologyFunctor a.left m).obj S => f.hom z)
    (sourceCoefficientCycleClass_naturality a S m)
  have ht := congrArg (fun f : ModuleCat.of A (coefficientCycles (a.map F).right
      (S.map (exactCoefficientFunctor F)) m) ⟶
      (coefficientHomologyFunctor (a.map F).left m).obj (S.map (exactCoefficientFunctor F)) =>
        f.hom (exactCoefficientCycleLinearMap F a.right S m z))
    (sourceCoefficientCycleClass_naturality (a.map F) (S.map (exactCoefficientFunctor F)) m)
  change exactCoefficientHomologyLinearMap F a.left S m
      (((sourceCoefficientHomologyTransformation a m).app S).hom
        ((coefficientCycleClass a.right S m).hom z)) = _
  rw [hs, exactCoefficientHomologyLinearMap_class, exactCoefficientHomologyLinearMap_class, ht]
  apply congrArg (coefficientCycleClass (a.map F).left (S.map (exactCoefficientFunctor F)) m).hom
  exact exactCoefficientCycleLinearMap_source F a S m z

/-- **Actual raw source/exact homology transport retains the original scalar action.**
For original `F,a,S,m`, coefficient scalar `c:A`, and source vector `h`, both
source/exact paths give the same actual scalar multiple in the mapped source homology module.

Source: the earned raw source/exact square and native linear module maps.
-/
theorem exactCoefficientHomologyLinearMap_source_smul (c : A)
    (h : (coefficientHomologyFunctor a.right m).obj S) :
    exactCoefficientHomologyLinearMap F a.left S m
        (((sourceCoefficientHomologyTransformation a m).app S).hom (c • h)) =
      c • ((sourceCoefficientHomologyTransformation (a.map F) m).app
        (S.map (exactCoefficientFunctor F))).hom
        (exactCoefficientHomologyLinearMap F a.right S m h) := by
  rw [map_smul, map_smul, exactCoefficientHomologyLinearMap_source]

/-- **Original source comparisons transport actual exact-map killed homology vectors.**
For original `F,a,S,m`, if the actual exact image of a source vector `h` is zero,
the exact image of its original source-comparison vector is also zero.
No expected kernel or target-zero outcome is used to construct the maps.

Source: actual raw source/exact naturality and native source module-map zero preservation.
-/
theorem exactCoefficientHomologyLinearMap_source_kernel
    (h : (coefficientHomologyFunctor a.right m).obj S)
    (hh : exactCoefficientHomologyLinearMap F a.right S m h = 0) :
    exactCoefficientHomologyLinearMap F a.left S m
        (((sourceCoefficientHomologyTransformation a m).app S).hom h) = 0 := by
  rw [exactCoefficientHomologyLinearMap_source, hh, map_zero]

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
