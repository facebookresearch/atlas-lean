/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyInclusionNaturality
public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyModelFunctors

/-!
# Original maps of the actual two-stage short exact sequences

Original complex maps transport the actual right residual, joint cokernel,
and left cokernel. Their two native short-complex squares are earned from
residual inclusion and primary projection naturality. The native ULift charts
retain the independent target worlds, and these sequence maps preserve the
original identity and ordered composition without left-surjective data.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC wC uD vD wD uE vE wE uA

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {E : Type uE} [Category.{vE} E] [Abelian E] [HasExt.{wE} E]
  {A : Type uA} [Ring A]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : C ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {X Y : C} (r : Retract X Y)
  {S T : ShortComplex (CoefficientObstructionDiagram C A)} (b : S ⟶ T) (m : ℕ)

/-- **Original complex maps give native maps of the actual two-stage short exact sequences.**
For coefficient ring `A`, actual `F,G,r,b:S→T,m`, the three arrows are the
original residual, joint cokernel, and left cokernel maps with their native target-world charts.

Source: earned actual inclusion/primary naturality and native short-complex Hom squares.
-/
def jointExactHomologyTwoStageSequenceMap :
    jointExactHomologyTwoStageSequence F G r S m ⟶
      jointExactHomologyTwoStageSequence F G r T m where
  τ₁ := ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp
    ((jointExactHomologyResidualMap F G r b m).comp ULift.moduleEquiv.toLinearMap))
  τ₂ := ModuleCat.ofHom (jointExactHomologyCokernelMap F G r b m)
  τ₃ := ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp
    ((jointExactHomologyLeftCokernelMap F r b m).comp ULift.moduleEquiv.toLinearMap))
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    exact (jointExactHomologyResidualInclusion_naturality F G r b m q.down).symm
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    apply ULift.ext
    exact jointExactHomologyPrimaryProjection_naturality F G r b m q

/-- **The actual two-stage source arrow retains original residual quotient transport.**
For coefficient ring `A`, actual `F,G,r,b:S→T,m,q`, native `ULift.up q` maps
to the actual original residual quotient image in the same independent target world.

Source: original residual quotient map and native ULift linear chart.
-/
theorem jointExactHomologyTwoStageSequenceMap_first
    (q : (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)) ⧸
      jointExactHomologyRightKernelImage F G r S m) :
    (jointExactHomologyTwoStageSequenceMap F G r b m).τ₁ (ULift.up q) =
      ULift.up (jointExactHomologyResidualMap F G r b m q) := rfl

/-- **The actual two-stage middle arrow retains original joint cokernel transport.**
For coefficient ring `A`, actual `F,G,r,b:S→T,m,q`, its value is the actual
original joint image-quotient map, with the one shared source image retained.

Source: actual original joint cokernel map in the native sequence.
-/
theorem jointExactHomologyTwoStageSequenceMap_middle
    (q : ((coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) ⧸
        (jointExactHomologyLinearMap F G r S m).range) :
    (jointExactHomologyTwoStageSequenceMap F G r b m).τ₂ q =
      jointExactHomologyCokernelMap F G r b m q := rfl

/-- **The actual two-stage final arrow retains original left cokernel transport.**
For coefficient ring `A`, actual `F,G,r,b:S→T,m,q`, native `ULift.up q` maps
to the actual left comparison-image quotient map in the original left target world.

Source: actual original left cokernel map and native ULift linear chart.
-/
theorem jointExactHomologyTwoStageSequenceMap_last
    (q : (coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ⧸
      (exactCoefficientHomologyLinearMap F r S m).range) :
    (jointExactHomologyTwoStageSequenceMap F G r b m).τ₃ (ULift.up q) =
      ULift.up (jointExactHomologyLeftCokernelMap F r b m q) := rfl

/-- **The actual two-stage sequence map retains the original identity.**
For coefficient ring `A`, actual `F,G,r,m,S`, each of its three actual quotient
maps fixes original representatives, and native ULift retains those same vectors.

Source: actual residual/joint/left quotient identities and native short-complex Hom extensionality.
-/
theorem jointExactHomologyTwoStageSequenceMap_id
    (S : ShortComplex (CoefficientObstructionDiagram C A)) :
    jointExactHomologyTwoStageSequenceMap F G r (𝟙 S) m =
      𝟙 (jointExactHomologyTwoStageSequence F G r S m) := by
  apply ShortComplex.hom_ext
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    apply ULift.ext
    exact jointExactHomologyResidualMap_id F G r m S q.down
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact jointExactHomologyCokernelMap_id F G r m S
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    apply ULift.ext
    exact jointExactHomologyLeftCokernelMap_id F r m S q.down

/-- **The actual two-stage sequence maps retain original ordered composition.**
For coefficient ring `A`, actual `F,G,r,b:S→T,c:T→U,m`, their three quotient
coordinates follow the same original order through the native target-world charts.

Source: actual residual/joint/left quotient composition and native short-complex Hom extensionality.
-/
theorem jointExactHomologyTwoStageSequenceMap_comp
    {U : ShortComplex (CoefficientObstructionDiagram C A)} (c : T ⟶ U) :
    jointExactHomologyTwoStageSequenceMap F G r (b ≫ c) m =
      jointExactHomologyTwoStageSequenceMap F G r b m ≫
        jointExactHomologyTwoStageSequenceMap F G r c m := by
  apply ShortComplex.hom_ext
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    apply ULift.ext
    exact jointExactHomologyResidualMap_comp F G r m b c q.down
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact jointExactHomologyCokernelMap_comp F G r m b c
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    apply ULift.ext
    exact jointExactHomologyLeftCokernelMap_comp F r b m c q.down

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
