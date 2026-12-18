/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.HigherExtIntertwiningZeroDegreeDetection
public import MathlibExt.CategoryTheory.Abelian.Ext.TwoStageHigherExtObstruction

/-!
# Actual coefficient source refinements of two-stage higher Ext lifting

The published two-stage sequence and higher lift functor are reused. Actual
source coefficient representations and their original intertwining equations
give natural coefficient-linear maps of those higher lift quotients and their
native boundary/kernel charts. Original Ext degree `m`, higher degree `n`,
and all displayed source/category/coefficient universes remain independent.
No expected linear refinement, End-ring map, or comparison Iso is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC wC uD vD wD uE vE wE uA wH uB

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasExt.{wE} E]
  {A : Type uA} [Ring A] {B : Type uB} [Ring B]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : C ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {X Y : C} (r : Retract X Y)
  [HasExt.{wH} (ModuleCat.{max wD wE} A)]
  {M M' : ModuleCat.{max wD wE} A}
  (θ : B →+* (End M)ᵐᵒᵖ) (θ' : B →+* (End M')ᵐᵒᵖ) (u : M' ⟶ M)
  (hu : ∀ b : B, (θ' b).unop.asHom ≫ u = u ≫ (θ b).unop.asHom)
  (m n : ℕ)

/-- **Actual coefficient source intertwiners give the native two-stage higher quotient
transformation.**
For actual `F,G,r,θ,θ',u,hu,m,n`, this is native whiskering of the checked
coefficient higher quotient transformation by the published two-stage sequence functor.

Source: actual two-stage sequence functor and checked native coefficient quotient transformations.
-/
def twoStageCoefficientLiftTransformation :
    twoStageHigherExtLiftFunctor F G r M m n ⋙ ModuleCat.restrictScalars θ ⟶
      twoStageHigherExtLiftFunctor F G r M' m n ⋙ ModuleCat.restrictScalars θ' :=
  Functor.whiskerLeft (jointExactHomologyTwoStageFunctor F G r m)
    (SourceEnd.coefficientLiftPrecompositionTransformation θ θ' u hu n)

/-- **The actual two-stage higher coefficient transformation retains each native quotient
refinement.**
For actual `F,G,r,θ,θ',u,hu,m,n,S`, its component is the checked coefficient-
linear native source map of the actual two-stage higher lift quotient.

Source: native whiskered transformation component and actual two-stage higher quotient.
-/
theorem twoStageCoefficientLiftTransformation_app
    (S : ShortComplex (CoefficientObstructionDiagram C A)) :
    (twoStageCoefficientLiftTransformation F G r θ θ' u hu m n).app S =
      SourceEnd.coefficientLiftPrecomposition θ θ' u hu
        (jointExactHomologyTwoStageSequence F G r S m) n := rfl

/-- **The actual coefficient source refinement commutes with the two-stage higher boundary.**
For actual `F,G,r,θ,θ',u,hu,m,n,S`, native scalar restriction retains the
earned two-stage boundary, and the source coefficient map satisfies its actual linear square.

Source: checked native short-exact source coefficient boundary naturality.
-/
theorem twoStageCoefficientPrecomposition_boundary
    (S : ShortComplex (CoefficientObstructionDiagram C A)) :
    (ModuleCat.restrictScalars θ).map (twoStageHigherExtBoundary F G r M S m n) ≫
        SourceEnd.coefficientPrecomposition θ θ' u hu
          (jointExactHomologyTwoStageSequence F G r S m).X₁ (n + 1) =
      SourceEnd.coefficientPrecomposition θ θ' u hu
        (jointExactHomologyTwoStageSequence F G r S m).X₃ n ≫
          (ModuleCat.restrictScalars θ').map (twoStageHigherExtBoundary F G r M' S m n) :=
  SourceEnd.coefficientPrecomposition_boundary_naturality θ θ' u hu n
    (jointExactHomologyTwoStageSequence F G r S m)
    (jointExactHomologyTwoStageSequence_shortExact F G r S m)

/-- **The actual coefficient-linear two-stage higher quotient map retains its boundary-image
chart.**
For actual `F,G,r,θ,θ',u,hu,m,n,S`, the restricted native quotient chart
commutes with the checked coefficient source map and its actual boundary-image refinement.

Source: checked coefficient-linear higher quotient/boundary-image naturality on the actual sequence.
-/
theorem twoStageCoefficientLiftQuotientEquiv
    (S : ShortComplex (CoefficientObstructionDiagram C A)) :
    (ModuleCat.restrictScalars θ).map (ModuleCat.ofHom
      (SourceEnd.shortExactLiftQuotientEquiv M (jointExactHomologyTwoStageSequence F G r S m)
        (jointExactHomologyTwoStageSequence_shortExact F G r S m) n).toLinearMap) ≫
          SourceEnd.coefficientBoundaryImagePrecomposition θ θ' u hu
            (jointExactHomologyTwoStageSequence F G r S m) n
              (jointExactHomologyTwoStageSequence_shortExact F G r S m) =
      SourceEnd.coefficientLiftPrecomposition θ θ' u hu
        (jointExactHomologyTwoStageSequence F G r S m) n ≫
          (ModuleCat.restrictScalars θ').map (ModuleCat.ofHom
            (SourceEnd.shortExactLiftQuotientEquiv M' (jointExactHomologyTwoStageSequence F G r S m)
              (jointExactHomologyTwoStageSequence_shortExact F G r S m) n).toLinearMap) :=
  SourceEnd.coefficientLiftQuotientEquiv_naturality θ θ' u hu
    (jointExactHomologyTwoStageSequence F G r S m) n
      (jointExactHomologyTwoStageSequence_shortExact F G r S m)

/-- **The actual coefficient-linear two-stage higher quotient map retains the adjacent kernel
chart.**
For actual `F,G,r,θ,θ',u,hu,m,n,S`, the restricted actual kernel chart
commutes with the checked coefficient source quotient and native kernel refinements.

Source: checked coefficient-linear higher quotient/kernel naturality on the actual sequence.
-/
theorem twoStageCoefficientLiftKernelEquiv
    (S : ShortComplex (CoefficientObstructionDiagram C A)) :
    (ModuleCat.restrictScalars θ).map (ModuleCat.ofHom
      (SourceEnd.shortExactLiftQuotientKernelEquiv M (jointExactHomologyTwoStageSequence F G r S m)
        (jointExactHomologyTwoStageSequence_shortExact F G r S m) n).toLinearMap) ≫
          SourceEnd.coefficientHigherKernelPrecomposition θ θ' u hu
            (jointExactHomologyTwoStageSequence F G r S m) n =
      SourceEnd.coefficientLiftPrecomposition θ θ' u hu
        (jointExactHomologyTwoStageSequence F G r S m) n ≫
          (ModuleCat.restrictScalars θ').map (ModuleCat.ofHom
            (SourceEnd.shortExactLiftQuotientKernelEquiv M'
              (jointExactHomologyTwoStageSequence F G r S m)
                (jointExactHomologyTwoStageSequence_shortExact F G r S m) n).toLinearMap) :=
  SourceEnd.coefficientLiftQuotientKernelEquiv_naturality θ θ' u hu
    (jointExactHomologyTwoStageSequence F G r S m) n
      (jointExactHomologyTwoStageSequence_shortExact F G r S m)

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
