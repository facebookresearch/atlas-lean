/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyNaturality

/-!
# Original-map naturality of the actual joint cokernel quotient

An original complex map preserves the joint homology image and the actual
product-boundary/shared-cycle span. Native quotient maps therefore act on both
joint cokernel models. Their square is proved on original target cycle pairs,
retaining the same source complex map in the two independent target worlds.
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

/-- **Original target homology maps preserve the actual joint comparison image.**
For original `F,G,b,r,m`, an image vector has one source homology witness. Its
two target images are the joint comparison of `H_C(b)` of that same witness.

Source: earned original joint homology naturality and native range membership.
-/
theorem jointExactHomologyTargetMap_range
    (p : (coefficientHomologyFunctor (r.map F) m).obj
        (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)))
    (hp : p ∈ (jointExactHomologyLinearMap F G r S m).range) :
    jointExactHomologyTargetMap F G r b m p ∈
      (jointExactHomologyLinearMap F G r T m).range := by
  obtain ⟨h, rfl⟩ := hp
  exact ⟨((coefficientHomologyFunctor r m).map b).hom h,
    jointExactHomologyLinearMap_naturality F G r b m h⟩

/-- **Original complex maps descend to the actual joint homology-image quotient.**
For original `F,G,b,r,m`, this is the native quotient map of the actual product
target homology map, with joint image containment proved using one source witness.

Source: actual joint range containment and native `Submodule.mapQ`.
-/
def jointExactHomologyCokernelMap :
    (((coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) ⧸
        (jointExactHomologyLinearMap F G r S m).range) →ₗ[A]
    (((coefficientHomologyFunctor (r.map F) m).obj (T.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (T.map (exactCoefficientFunctor G))) ⧸
        (jointExactHomologyLinearMap F G r T m).range) :=
  (jointExactHomologyLinearMap F G r S m).range.mapQ _
    (jointExactHomologyTargetMap F G r b m)
    (fun p hp => jointExactHomologyTargetMap_range F G r b m p hp)

/-- **Original target cycle maps preserve the actual product-boundary/shared-image span.**
For original `F,G,b,r,m`, product boundaries retain their two boundary witnesses.
A shared source cycle image retains the one source cycle transported by `b`.

Source: original product-boundary transport and earned joint cycle naturality.
-/
theorem jointExactHomologyTargetCycleMap_span :
    jointExactHomologyCokernelSpan F G r S m ≤
      (jointExactHomologyCokernelSpan F G r T m).comap
        (jointExactHomologyTargetCycleMap F G r b m) := by
  apply sup_le
  · intro p hp
    exact le_sup_left (jointExactHomologyTargetCycleMap_boundaries F G r b m p hp)
  · rintro p ⟨z, rfl⟩
    apply le_sup_right
    exact ⟨(coefficientCycleMap r b m).hom z,
      jointExactHomologyCycleMap_naturality F G r b m z⟩

/-- **Original complex maps induce the actual joint target cycle-span quotient map.**
For original `F,G,b,r,m`, native quotient mapping uses the original product cycle
map and the proved product-boundary/shared-image containment.

Source: actual original span preservation and native quotient descent.
-/
def jointExactHomologyCokernelModelMap :
    ((coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m ×
      coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m) ⧸
        jointExactHomologyCokernelSpan F G r S m) →ₗ[A]
    ((coefficientCycles (r.map F) (T.map (exactCoefficientFunctor F)) m ×
      coefficientCycles (r.map G) (T.map (exactCoefficientFunctor G)) m) ⧸
        jointExactHomologyCokernelSpan F G r T m) :=
  (jointExactHomologyCokernelSpan F G r S m).mapQ _
    (jointExactHomologyTargetCycleMap F G r b m)
    (jointExactHomologyTargetCycleMap_span F G r b m)

/-- **The original joint cokernel class map commutes with actual quotient transport.**
For original `F,G,b,r,m,p`, quotient transport of the target class of `p` is the
target class of its original product cycle image, modulo the transported joint image.

Source: earned target product class naturality and native quotient representative equations.
-/
theorem jointExactHomologyCokernelClassMap_naturality
    (p : coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m ×
      coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m) :
    jointExactHomologyCokernelMap F G r b m (jointExactHomologyCokernelClassMap F G r S m p) =
      jointExactHomologyCokernelClassMap F G r T m
        (jointExactHomologyTargetCycleMap F G r b m p) := by
  change Submodule.Quotient.mk
    (jointExactHomologyTargetMap F G r b m (jointExactHomologyTargetClassMap F G r S m p)) =
      Submodule.Quotient.mk
        (jointExactHomologyTargetClassMap F G r T m (jointExactHomologyTargetCycleMap F G r b m p))
  exact congrArg (jointExactHomologyLinearMap F G r T m).range.mkQ
    (jointExactHomologyTargetClassMap_naturality F G r b m p)

/-- **The actual joint cokernel cycle chart is natural for original complex maps.**
For original `F,G,b,r,m,z`, its earned quotient chart intertwines the original
target cycle-span map and the actual target homology-image quotient map.

Source: actual joint cokernel class representatives and original class-map naturality.
-/
theorem jointExactHomologyCokernelModelMap_naturality
    (z : (coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m ×
      coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m) ⧸
        jointExactHomologyCokernelSpan F G r S m) :
    jointExactHomologyCokernelEquiv F G r T m (jointExactHomologyCokernelModelMap F G r b m z) =
      jointExactHomologyCokernelMap F G r b m (jointExactHomologyCokernelEquiv F G r S m z) := by
  refine Quotient.inductionOn' z ?_
  intro p
  change jointExactHomologyCokernelEquiv F G r T m
    (Submodule.Quotient.mk (jointExactHomologyTargetCycleMap F G r b m p)) = _
  rw [jointExactHomologyCokernelEquiv_mk, jointExactHomologyCokernelEquiv_mk]
  exact (jointExactHomologyCokernelClassMap_naturality F G r b m p).symm

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
