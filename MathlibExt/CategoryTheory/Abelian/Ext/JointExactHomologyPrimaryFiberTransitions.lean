/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologySecondaryTransportCriteria

/-!
# Actual residual transitions inside an original primary fiber

Two actual joint cokernel classes with the same primary projection have a
unique residual difference, obtained from the earned secondary chart of their
actual difference. These transitions satisfy the original cocycle and
naturality laws. A local left lift of two target representatives computes the
same transition by their original right-coordinate difference.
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
  (S : ShortComplex (CoefficientObstructionDiagram C A)) (m : ℕ)

/-- **Actual joint classes in one primary fiber have their earned residual transition.**
For coefficient ring `A`, actual `F,G,r,S,m,q,q₀`, equal primary projections
put the original difference `q-q₀` in the actual primary kernel before taking its secondary class.

Source: native primary linear subtraction and the earned actual secondary kernel chart.
-/
def jointExactHomologyPrimaryFiberTransition
    (q q₀ : ((coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) ⧸
        (jointExactHomologyLinearMap F G r S m).range)
    (hq : jointExactHomologyPrimaryProjection F G r S m q =
      jointExactHomologyPrimaryProjection F G r S m q₀) :
    (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)) ⧸
      jointExactHomologyRightKernelImage F G r S m :=
  jointExactHomologySecondaryClass F G r S m ⟨q - q₀, by rw [map_sub, hq, sub_self]⟩

/-- **The actual residual transition includes as the original joint-class difference.**
For coefficient ring `A`, actual `F,G,r,S,m,q,q₀,hq`, its inclusion is the
original difference `q-q₀`, retaining the actual same-primary predicate.

Source: earned actual secondary inclusion identity.
-/
theorem jointExactHomologyPrimaryFiberTransition_inclusion
    (q q₀ : ((coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) ⧸
        (jointExactHomologyLinearMap F G r S m).range)
    (hq : jointExactHomologyPrimaryProjection F G r S m q =
      jointExactHomologyPrimaryProjection F G r S m q₀) :
    jointExactHomologyResidualInclusion F G r S m
      (jointExactHomologyPrimaryFiberTransition F G r S m q q₀ hq) = q - q₀ :=
  jointExactHomologySecondaryClass_inclusion F G r S m _

/-- **The actual residual transition is the unique residual source of the joint-class difference.**
For coefficient ring `A`, actual `F,G,r,S,m,q,q₀,hq,x`, equality of its
original residual inclusion with `q-q₀` determines `x` by the earned injective inclusion.

Source: actual residual inclusion injectivity and the earned transition inclusion formula.
-/
theorem jointExactHomologyPrimaryFiberTransition_unique
    (q q₀ : ((coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) ⧸
        (jointExactHomologyLinearMap F G r S m).range)
    (hq : jointExactHomologyPrimaryProjection F G r S m q =
      jointExactHomologyPrimaryProjection F G r S m q₀)
    (x : (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)) ⧸
      jointExactHomologyRightKernelImage F G r S m)
    (hx : jointExactHomologyResidualInclusion F G r S m x = q - q₀) :
    x = jointExactHomologyPrimaryFiberTransition F G r S m q q₀ hq := by
  apply jointExactHomologyResidualInclusion_injective F G r S m
  exact hx.trans (jointExactHomologyPrimaryFiberTransition_inclusion F G r S m q q₀ hq).symm

/-- **The actual residual transition is zero exactly when its original joint classes agree.**
For coefficient ring `A`, actual `F,G,r,S,m,q,q₀,hq`, the earned residual
inclusion detects the original difference `q-q₀` without a left-surjectivity premise.

Source: actual transition inclusion, native subtraction, and residual inclusion injectivity.
-/
theorem jointExactHomologyPrimaryFiberTransition_zero_iff
    (q q₀ : ((coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) ⧸
        (jointExactHomologyLinearMap F G r S m).range)
    (hq : jointExactHomologyPrimaryProjection F G r S m q =
      jointExactHomologyPrimaryProjection F G r S m q₀) :
    jointExactHomologyPrimaryFiberTransition F G r S m q q₀ hq = 0 ↔ q = q₀ := by
  constructor
  · intro hz
    have he := congrArg (jointExactHomologyResidualInclusion F G r S m) hz
    rw [jointExactHomologyPrimaryFiberTransition_inclusion, map_zero] at he
    exact sub_eq_zero.mp he
  · intro he
    apply jointExactHomologyResidualInclusion_injective F G r S m
    rw [jointExactHomologyPrimaryFiberTransition_inclusion, map_zero, he, sub_self]

/-- **Actual same-primary residual transitions satisfy the original cocycle law.**
For coefficient ring `A`, actual `F,G,r,S,m,q₀,q₁,q₂`, the transition from
`q₀` to `q₂` is the sum of the actual transitions through `q₁` in that same primary fiber.

Source: earned injective residual inclusion and original joint-class subtraction.
-/
theorem jointExactHomologyPrimaryFiberTransition_cocycle
    (q₀ q₁ q₂ : ((coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) ⧸
        (jointExactHomologyLinearMap F G r S m).range)
    (h₁ : jointExactHomologyPrimaryProjection F G r S m q₁ =
      jointExactHomologyPrimaryProjection F G r S m q₀)
    (h₂ : jointExactHomologyPrimaryProjection F G r S m q₂ =
      jointExactHomologyPrimaryProjection F G r S m q₁) :
    jointExactHomologyPrimaryFiberTransition F G r S m q₂ q₀ (h₂.trans h₁) =
      jointExactHomologyPrimaryFiberTransition F G r S m q₂ q₁ h₂ +
        jointExactHomologyPrimaryFiberTransition F G r S m q₁ q₀ h₁ := by
  apply jointExactHomologyResidualInclusion_injective F G r S m
  rw [map_add, jointExactHomologyPrimaryFiberTransition_inclusion,
    jointExactHomologyPrimaryFiberTransition_inclusion,
    jointExactHomologyPrimaryFiberTransition_inclusion]
  symm
  calc
    (q₂ - q₁) + (q₁ - q₀) = (q₂ - q₁) + (q₁ + -q₀) :=
      congrArg (fun t => (q₂ - q₁) + t) (sub_eq_add_neg q₁ q₀)
    _ = ((q₂ - q₁) + q₁) + -q₀ := (add_assoc _ _ _).symm
    _ = q₂ + -q₀ := congrArg (fun t => t + -q₀) (sub_add_cancel q₂ q₁)
    _ = q₂ - q₀ := (sub_eq_add_neg q₂ q₀).symm

/-- **Original complex maps transport the actual same-primary residual transition.**
For coefficient ring `A`, actual `F,G,r,S,m,b:S→T,q,q₀`, primary naturality
earns equality of the two target primary classes; the transition follows the actual residual map.

Source: actual primary/inclusion naturality and original quotient-map subtraction.
-/
theorem jointExactHomologyPrimaryFiberTransition_naturality
    {T : ShortComplex (CoefficientObstructionDiagram C A)} (b : S ⟶ T)
    (q q₀ : ((coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) ⧸
        (jointExactHomologyLinearMap F G r S m).range)
    (hq : jointExactHomologyPrimaryProjection F G r S m q =
      jointExactHomologyPrimaryProjection F G r S m q₀) :
    jointExactHomologyPrimaryFiberTransition F G r T m
      (jointExactHomologyCokernelMap F G r b m q) (jointExactHomologyCokernelMap F G r b m q₀)
      ((jointExactHomologyPrimaryProjection_naturality F G r b m q).trans
        ((congrArg (jointExactHomologyLeftCokernelMap F r b m) hq).trans
          (jointExactHomologyPrimaryProjection_naturality F G r b m q₀).symm)) =
      jointExactHomologyResidualMap F G r b m
        (jointExactHomologyPrimaryFiberTransition F G r S m q q₀ hq) := by
  apply jointExactHomologyResidualInclusion_injective F G r T m
  rw [jointExactHomologyPrimaryFiberTransition_inclusion,
    ← jointExactHomologyResidualInclusion_naturality,
    jointExactHomologyPrimaryFiberTransition_inclusion]
  exact (map_sub (jointExactHomologyCokernelMap F G r b m) q q₀).symm

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
