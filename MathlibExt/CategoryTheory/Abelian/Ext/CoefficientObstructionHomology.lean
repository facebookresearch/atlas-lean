/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientObstructionSourceNaturality
public import Mathlib.Algebra.Homology.ShortComplex.Abelian

/-!
# Native homology of original coefficient obstruction complexes

An original short complex of actual coefficient diagrams maps to a short
complex of the earned quotient modules. Its homology uses the native module
kernel/cokernel construction. Original source comparisons give natural homology
maps, with no preservation of exactness or expected homology isomorphism assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {A : Type uA} [Ring A] {X Y : C} (r : Retract X Y)

/-- **Original coefficient complexes have their earned native module homology functor.**
For actual `S` in `ShortComplex (CoefficientObstructionDiagram C A)`, the object is
\(H(Q_r^m(S))\), where both maps are the actual quotient-module maps of `S.f,S.g`.

Source: the proved additive quotient-module functor and native short-complex homology.
-/
def coefficientHomologyFunctor (m : ℕ) :
    ShortComplex (CoefficientObstructionDiagram C A) ⥤ ModuleCat.{w} A :=
  (coefficientFunctor r m).mapShortComplex ⋙ ShortComplex.homologyFunctor (ModuleCat.{w} A)

/-- **The earned quotient-module complex has the original actual two coefficient maps.**
For original `S` and degree `m`, its two maps are
\(Q_r^m(S.f),Q_r^m(S.g)\); their product is zero by the original `S.zero` equation.

Source: native additive-functor transport of the actual original short complex.
-/
theorem coefficientComplex_maps
    (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ) :
    (S.map (coefficientFunctor r m)).f = coefficientMap r S.f m ∧
      (S.map (coefficientFunctor r m)).g = coefficientMap r S.g m := ⟨rfl, rfl⟩

/-- **The actual homology map is the native map on the original three quotient maps.**
For original `b:S→T`, \(H_r^m(b)=H(Q_r^m(b))\), with components
`coefficientMap b.τ₁`, `coefficientMap b.τ₂`, and `coefficientMap b.τ₃`.

Source: native mapping of the original short-complex morphism and native homology.
-/
theorem coefficientHomologyFunctor_map
    {S T : ShortComplex (CoefficientObstructionDiagram C A)} (b : S ⟶ T) (m : ℕ) :
    (coefficientHomologyFunctor r m).map b =
      ShortComplex.homologyMap ((coefficientFunctor r m).mapShortComplex.map b) := rfl

variable {X' Y' : C} {f : X ⟶ X'} {g : Y ⟶ Y'} (a : RetractArrow f g)

/-- **Actual source comparisons are natural on original coefficient short complexes.**
For a source retract arrow `a`, each component at `S` consists of the three original
source module maps, and every original complex map retains both source squares.

Source: native short-complex transport of the earned source module transformation.
-/
def sourceCoefficientComplexTransformation (m : ℕ) :
    (coefficientFunctor (A := A) a.right m).mapShortComplex ⟶
      (coefficientFunctor (A := A) a.left m).mapShortComplex where
  app S := S.mapNatTrans (sourceModuleTransformation a m)
  naturality b := by
    apply ShortComplex.Hom.ext
    · exact sourceModuleMap_naturality a b.τ₁ m
    · exact sourceModuleMap_naturality a b.τ₂ m
    · exact sourceModuleMap_naturality a b.τ₃ m

/-- **Actual source comparisons induce a native module-valued homology transformation.**
For the original source arrow `a` and degree `m`,
\(H(Q_{a.right,A}^m(S))\to H(Q_{a.left,A}^m(S))\) is the native homology map
of the actual three-component source comparison.

Source: actual short-complex source naturality followed by native homology.
-/
def sourceCoefficientHomologyTransformation (m : ℕ) :
    coefficientHomologyFunctor (A := A) a.right m ⟶
      coefficientHomologyFunctor (A := A) a.left m :=
  Functor.whiskerRight (sourceCoefficientComplexTransformation a m)
    (ShortComplex.homologyFunctor (ModuleCat.{w} A))

/-- **The source homology comparison is the native map of the actual source complex.**
For original `S`, its component is \(H(S.mapNatTrans(Q(a)))\), with no supplied
homology outcome and no termwise injective or projective assumption on `S`.

Source: native homology applied to the actual source-comparison morphism.
-/
theorem sourceCoefficientHomologyTransformation_app
    (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ) :
    (sourceCoefficientHomologyTransformation a m).app S =
      ShortComplex.homologyMap (S.mapNatTrans (sourceModuleTransformation a m)) := rfl

/-- **Original complex maps commute with the earned source homology comparison.**
For original `b:S→T`,
\(H_{left}(b)H(a)_S=H(a)_TH_{right}(b)\) as native `A`-linear maps.

Source: naturality of the actual source homology transformation.
-/
theorem sourceCoefficientHomology_naturality
    {S T : ShortComplex (CoefficientObstructionDiagram C A)} (b : S ⟶ T) (m : ℕ) :
    (coefficientHomologyFunctor a.right m).map b ≫
        (sourceCoefficientHomologyTransformation a m).app T =
      (sourceCoefficientHomologyTransformation a m).app S ≫
        (coefficientHomologyFunctor a.left m).map b :=
  (sourceCoefficientHomologyTransformation a m).naturality b

/-- **Native homology comparisons compose with original complex maps in the actual order.**
For original `b:S→T`, `c:T→U`, the source comparison commutes with the composite
\(H(c)H(b)\), without requiring either original complex map to be invertible.

Source: the actual source homology square and native functor composition.
-/
theorem sourceCoefficientHomology_composite
    {S T U : ShortComplex (CoefficientObstructionDiagram C A)}
    (b : S ⟶ T) (c : T ⟶ U) (m : ℕ) :
    (coefficientHomologyFunctor a.right m).map b ≫
        (coefficientHomologyFunctor a.right m).map c ≫
        (sourceCoefficientHomologyTransformation a m).app U =
      (sourceCoefficientHomologyTransformation a m).app S ≫
        (coefficientHomologyFunctor a.left m).map b ≫
        (coefficientHomologyFunctor a.left m).map c := by
  simpa only [Functor.map_comp, Category.assoc] using
    sourceCoefficientHomology_naturality a (b ≫ c) m

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
