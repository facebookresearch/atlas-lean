/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientHomologyPresentationMaps
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientObstructionHomology

/-!
# Actual source-retract maps on cycle/boundary homology presentations

The published actual source module transformation maps the native module
complexes. Native left-homology map data gives its concrete cycle and quotient
maps, retaining the original middle-component and first-boundary squares.
The actual presentation comparisons are natural for original coefficient
complex maps. No desired source presentation map is assumed or rebuilt.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {A : Type uA} [Ring A] {X Y X' Y' : C} {f : X ⟶ X'} {g : Y ⟶ Y'}
  (a : RetractArrow f g) (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ)

private def sourcePresentationData : ShortComplex.LeftHomologyMapData
    (S.mapNatTrans (sourceModuleTransformation a m))
    (S.map (coefficientFunctor a.right m)).moduleCatLeftHomologyData
    (S.map (coefficientFunctor a.left m)).moduleCatLeftHomologyData := default

/-- **The original source comparison induces the actual native concrete cycle map.**
For ring `A`, actual source arrow `a`, original coefficient complex `S`, and degree `m`,
the map \(Z_{a.right}^m(S)\to Z_{a.left}^m(S)\) is the native cycle map of the
published actual source module comparison.

Source: native left-homology map data on the actual source-comparison complex morphism.
-/
def sourceCoefficientCycleMap : ModuleCat.of A (coefficientCycles a.right S m) ⟶
    ModuleCat.of A (coefficientCycles a.left S m) :=
  (sourcePresentationData a S m).φK

/-- **The original source comparison induces the actual native presentation quotient map.**
For original `a,S,m`, the map \(P_{a.right}^m(S)\to P_{a.left}^m(S)\) is the native
homology-data quotient map of the same original source comparison.

Source: native actual cycle/boundary presentation mapping, not an expected quotient map.
-/
def sourceCoefficientPresentationMap :
    coefficientPresentationModule a.right S m ⟶ coefficientPresentationModule a.left S m :=
  (sourcePresentationData a S m).φH

/-- **The actual concrete source cycle map retains the original middle module component.**
For original `a,S,m` and cycle `z`, its middle vector is \(Q(a)_{S.X_2}(z)\).

Source: the native cycle-map inclusion square of the actual source complex morphism.
-/
theorem sourceCoefficientCycleMap_val (z : coefficientCycles a.right S m) :
    ((sourceCoefficientCycleMap a S m).hom z).val =
      (sourceModuleMap a S.X₂ m).hom z.val :=
  congrArg (fun f : ModuleCat.of A (coefficientCycles a.right S m) ⟶
    coefficientObject a.left S.X₂ m => f.hom z) (sourcePresentationData a S m).commi

/-- **The actual source cycle map retains the original first-boundary square.**
For original `a,S,m`,
\(Z(a)Q_{right}(S.f)=Q_{left}(S.f)Q(a)_{S.X_1}\) in the actual cycle modules.

Source: the native first-map corestriction square of the actual source complex morphism.
-/
theorem sourceCoefficientCycleMap_toCycles :
    ModuleCat.ofHom (coefficientToCycles a.right S m) ≫ sourceCoefficientCycleMap a S m =
      sourceModuleMap a S.X₁ m ≫ ModuleCat.ofHom (coefficientToCycles a.left S m) :=
  (sourcePresentationData a S m).commf'

/-- **The actual source presentation map retains its original quotient-class projection.**
For original `a,S,m`, \(P(a)[z]=[Z(a)(z)]\) under the native actual boundary quotients.

Source: the native homology-data projection square on the actual source cycle map.
-/
theorem sourceCoefficientPresentationMap_projection :
    ModuleCat.ofHom (coefficientBoundaries a.right S m).mkQ ≫
        sourceCoefficientPresentationMap a S m =
      sourceCoefficientCycleMap a S m ≫ ModuleCat.ofHom (coefficientBoundaries a.left S m).mkQ :=
  (sourcePresentationData a S m).commπ

/-- **The actual source presentation map sends an original cycle representative
to its source image.**
For original `a,S,m` and `z∈Z_{right}^m(S)`,
\(P(a)([z])=[Z(a)(z)]\).

Source: the actual native source presentation projection equation.
-/
theorem sourceCoefficientPresentationMap_mk (z : coefficientCycles a.right S m) :
    (sourceCoefficientPresentationMap a S m).hom (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ((sourceCoefficientCycleMap a S m).hom z) :=
  congrArg (fun f : ModuleCat.of A (coefficientCycles a.right S m) ⟶
    coefficientPresentationModule a.left S m => f.hom z)
    (sourceCoefficientPresentationMap_projection a S m)

/-- **Actual source presentation maps retain the original native homology square.**
For original `a,S,m`, \(e_{left}H(Q(a))=P(a)e_{right}\), with the earned native
homology presentation charts.

Source: native homology map data of the actual source-comparison complex morphism.
-/
theorem sourceCoefficientPresentationMap_homology :
    (sourceCoefficientHomologyTransformation a m).app S ≫
        (coefficientHomologyPresentationIso a.left S m).hom =
      (coefficientHomologyPresentationIso a.right S m).hom ≫
        sourceCoefficientPresentationMap a S m :=
  (sourcePresentationData a S m).homologyMap_comm

/-- **Actual source presentation maps are natural for original coefficient complex morphisms.**
For original `b:S→T`, \(P_{left}(b)P(a)_S=P(a)_TP_{right}(b)\).

Source: actual source homology naturality and the earned original presentation charts.
-/
theorem sourceCoefficientPresentationMap_naturality
    {T : ShortComplex (CoefficientObstructionDiagram C A)} (b : S ⟶ T) :
    (coefficientPresentationFunctor a.right m).map b ≫
        sourceCoefficientPresentationMap a T m =
      sourceCoefficientPresentationMap a S m ≫ (coefficientPresentationFunctor a.left m).map b := by
  apply (cancel_epi (coefficientHomologyPresentationIso a.right S m).hom).1
  calc
    _ = (coefficientHomologyFunctor a.right m).map b ≫
        ((coefficientHomologyPresentationIso a.right T m).hom ≫
          sourceCoefficientPresentationMap a T m) := by
      rw [← Category.assoc, ← coefficientHomologyPresentation_naturality, Category.assoc]
    _ = (coefficientHomologyFunctor a.right m).map b ≫
        ((sourceCoefficientHomologyTransformation a m).app T ≫
          (coefficientHomologyPresentationIso a.left T m).hom) := by
      rw [sourceCoefficientPresentationMap_homology]
    _ = ((sourceCoefficientHomologyTransformation a m).app S ≫
          (coefficientHomologyFunctor a.left m).map b) ≫
        (coefficientHomologyPresentationIso a.left T m).hom := by
      rw [← Category.assoc, sourceCoefficientHomology_naturality]
    _ = (sourceCoefficientHomologyTransformation a m).app S ≫
        ((coefficientHomologyPresentationIso a.left S m).hom ≫
          coefficientPresentationMap a.left b m) := by
      rw [Category.assoc, coefficientHomologyPresentation_naturality]
    _ = _ := by rw [← Category.assoc, sourceCoefficientPresentationMap_homology, Category.assoc]

/-- **The actual source comparisons form a natural transformation
of concrete presentation modules.**
For original `a,m`, \(P_{a.right}^m\Rightarrow P_{a.left}^m\) has the native source
cycle/boundary quotient map at every original coefficient complex.

Source: actual source presentation mapping and original-complex naturality.
-/
def sourceCoefficientPresentationTransformation :
    coefficientPresentationFunctor (A := A) a.right m ⟶
      coefficientPresentationFunctor (A := A) a.left m where
  app S := sourceCoefficientPresentationMap a S m
  naturality b := sourceCoefficientPresentationMap_naturality a _ m b

/-- **The original source cycle classes retain the actual native homology comparison.**
For original `a,S,m`, \(H(Q(a))[z]=[Z(a)(z)]\), with the actual source image of each
native cycle representative.

Source: native source homology and presentation squares on the actual quotient classes.
-/
theorem sourceCoefficientCycleClass_naturality :
    coefficientCycleClass a.right S m ≫ (sourceCoefficientHomologyTransformation a m).app S =
      sourceCoefficientCycleMap a S m ≫ coefficientCycleClass a.left S m := by
  apply (cancel_mono (coefficientHomologyPresentationIso a.left S m).hom).1
  calc
    _ = coefficientCycleClass a.right S m ≫
        ((coefficientHomologyPresentationIso a.right S m).hom ≫
          sourceCoefficientPresentationMap a S m) := by
      rw [Category.assoc, sourceCoefficientPresentationMap_homology]
    _ = ModuleCat.ofHom (coefficientBoundaries a.right S m).mkQ ≫
        sourceCoefficientPresentationMap a S m := by
      rw [← Category.assoc, coefficientCycleClass_projection]
    _ = sourceCoefficientCycleMap a S m ≫
        ModuleCat.ofHom (coefficientBoundaries a.left S m).mkQ :=
      sourceCoefficientPresentationMap_projection a S m
    _ = _ := by rw [← coefficientCycleClass_projection, ← Category.assoc]

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
