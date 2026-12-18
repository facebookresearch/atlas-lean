/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactCoefficientModuleTransport
public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientObstructionHomology
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Actual independent-world exact coefficient homology transport

The earned exact coefficient module transformation gives a native map of the
original coefficient complexes in a common universe. Native homology maps this
actual complex morphism. Native exact module ULift functors then identify those
homology objects with the lifted original source and target homology modules.
No homology comparison or isomorphism is supplied as input.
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

/-- **The actual independent-world coefficient module map induces original complex transport.**
For exact `F`, source `r`, and degree `m`, each original coefficient complex is
mapped by the three earned common-universe exact coefficient module morphisms.

Source: the actual module transformation and native original short-complex map transport.
-/
def jointExactCoefficientComplexTransformation (m : ℕ) :
    (coefficientFunctor (A := A) r m ⋙ ModuleCat.uliftFunctor.{wD, wC} A).mapShortComplex ⟶
      (exactCoefficientFunctor F ⋙ coefficientFunctor (r.map F) m ⋙
        ModuleCat.uliftFunctor.{wC, wD} A).mapShortComplex where
  app S := S.mapNatTrans (jointExactCoefficientTransformation F r m)
  naturality b := by
    apply ShortComplex.Hom.ext
    · exact (jointExactCoefficientTransformation F r m).naturality b.τ₁
    · exact (jointExactCoefficientTransformation F r m).naturality b.τ₂
    · exact (jointExactCoefficientTransformation F r m).naturality b.τ₃

/-- **Native homology maps the actual common-universe exact coefficient complex transformation.**
For exact `F,r,m`, both original module complexes live in `max wC wD`, and their
actual map induces the native module-valued homology transformation.

Source: actual original complex transport followed by native short-complex homology.
-/
def jointExactCoefficientHomologyTransformation (m : ℕ) :
    (coefficientFunctor (A := A) r m ⋙ ModuleCat.uliftFunctor.{wD, wC} A).mapShortComplex ⋙
        ShortComplex.homologyFunctor (ModuleCat.{max wC wD} A) ⟶
      (exactCoefficientFunctor F ⋙ coefficientFunctor (r.map F) m ⋙
          ModuleCat.uliftFunctor.{wC, wD} A).mapShortComplex ⋙
        ShortComplex.homologyFunctor (ModuleCat.{max wC wD} A) :=
  Functor.whiskerRight (jointExactCoefficientComplexTransformation F r m)
    (ShortComplex.homologyFunctor (ModuleCat.{max wC wD} A))

/-- **The actual common-universe homology component is the native original complex-map image.**
For original `S`, exact `F,r,m`, its component is
\(H(S.mapNatTrans(F_Q^{ULift}))\), with the actual three coefficient module maps.

Source: native homology of the earned original exact coefficient complex morphism.
-/
theorem jointExactCoefficientHomologyTransformation_app
    (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ) :
    (jointExactCoefficientHomologyTransformation F r m).app S =
      ShortComplex.homologyMap (S.mapNatTrans (jointExactCoefficientTransformation F r m)) := rfl

/-- **Native exact module ULift gives an actual map between lifted original coefficient
homologies.**
For exact `F,r,m`, the transformation is
\(ULift(H(Q_C^m(-)))\to ULift(H(Q_D^m(F(-))))\), with independent original Ext worlds.
The two native ULift homology isomorphisms are earned by the actual module lift functors.

Source: actual common-universe homology transport and native preserved-homology ULift charts.
-/
def jointNativeExactCoefficientHomologyTransformation (m : ℕ) :
    coefficientHomologyFunctor (A := A) r m ⋙ ModuleCat.uliftFunctor.{wD, wC} A ⟶
      (exactCoefficientFunctor F).mapShortComplex ⋙
        coefficientHomologyFunctor (r.map F) m ⋙ ModuleCat.uliftFunctor.{wC, wD} A :=
  Functor.whiskerLeft (coefficientFunctor (A := A) r m).mapShortComplex
      (ShortComplex.homologyFunctorIso (ModuleCat.uliftFunctor.{wD, wC} A)).inv ≫
    jointExactCoefficientHomologyTransformation F r m ≫
    Functor.whiskerLeft
      ((exactCoefficientFunctor F).mapShortComplex ⋙
        (coefficientFunctor (r.map F) m).mapShortComplex)
      (ShortComplex.homologyFunctorIso (ModuleCat.uliftFunctor.{wC, wD} A)).hom

/-- **The lifted original homology comparison retains its actual two native ULift charts.**
For original `S,F,r,m`, it is the inverse source ULift homology chart, the actual
native complex homology map, and the target ULift homology chart, in that order.

Source: native exact module ULift homology preservation and the original coefficient map.
-/
theorem jointNativeExactCoefficientHomologyTransformation_app
    (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ) :
    (jointNativeExactCoefficientHomologyTransformation F r m).app S =
      ((S.map (coefficientFunctor r m)).mapHomologyIso
          (ModuleCat.uliftFunctor.{wD, wC} A)).inv ≫
        (jointExactCoefficientHomologyTransformation F r m).app S ≫
        (((S.map (exactCoefficientFunctor F)).map (coefficientFunctor (r.map F) m)).mapHomologyIso
          (ModuleCat.uliftFunctor.{wC, wD} A)).hom := rfl

/-- **Original complex morphisms commute with the earned independent-world native
homology transport.**
For original `b:S→T`, exact `F,r,m`, the source and target native homology maps
commute with the lifted original comparison, with no universe equality assumption.

Source: naturality of the earned module-valued exact coefficient homology transformation.
-/
theorem jointNativeExactCoefficientHomology_naturality
    {S T : ShortComplex (CoefficientObstructionDiagram C A)} (b : S ⟶ T) (m : ℕ) :
    (ModuleCat.uliftFunctor.{wD, wC} A).map ((coefficientHomologyFunctor r m).map b) ≫
        (jointNativeExactCoefficientHomologyTransformation F r m).app T =
      (jointNativeExactCoefficientHomologyTransformation F r m).app S ≫
        (ModuleCat.uliftFunctor.{wC, wD} A).map ((coefficientHomologyFunctor (r.map F) m).map
          ((exactCoefficientFunctor F).mapShortComplex.map b)) :=
  (jointNativeExactCoefficientHomologyTransformation F r m).naturality b

/-- **Actual three-component module properties earn invertibility of the native lifted
homology map.**
For original `S,F,r,m`, an actual epi first comparison, iso middle comparison,
and mono right comparison make the native complex homology map invertible.
No homology-comparison isomorphism is an input hypothesis.

Source: the native short-complex epi/iso/mono homology criterion on actual coefficient maps.
-/
theorem jointExactCoefficientHomology_isIso
    (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ)
    [Epi (jointExactCoefficientMap F r S.X₁ m)]
    [IsIso (jointExactCoefficientMap F r S.X₂ m)]
    [Mono (jointExactCoefficientMap F r S.X₃ m)] :
    IsIso ((jointExactCoefficientHomologyTransformation F r m).app S) := by
  change IsIso (ShortComplex.homologyMap
    (S.mapNatTrans (jointExactCoefficientTransformation F r m)))
  infer_instance

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
