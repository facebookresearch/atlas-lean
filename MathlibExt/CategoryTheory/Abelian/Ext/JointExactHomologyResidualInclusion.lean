/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyPrimaryProjection

/-!
# Actual residual inclusion and the primary-projection kernel

The actual right-coordinate class map descends through its proved restricted
image kernel. The resulting residual inclusion is injective and its range is
exactly the actual primary-projection kernel. A primary-zero joint class has
one local left lift, which gives its residual representative; no global left
surjectivity or expected whole-cokernel residual isomorphism is used.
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

/-- **The actual right residual quotient includes in the original joint cokernel.**
For coefficient ring `A`, actual `F,G,r,S,m`, native quotient descent uses the
proved identity `ker(y↦[(0,y)])=G_H(ker F_H)` without a left surjectivity assumption.

Source: actual right-class kernel and native quotient lift.
-/
def jointExactHomologyResidualInclusion :
    ((coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)) ⧸
      jointExactHomologyRightKernelImage F G r S m) →ₗ[A]
    (((coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) ⧸
        (jointExactHomologyLinearMap F G r S m).range) :=
  (jointExactHomologyRightKernelImage F G r S m).liftQ
    (jointExactHomologyRightClassMap F G r S m) (by
      rw [jointExactHomologyRightClassMap_kernel] <;> exact le_rfl)

/-- **The actual residual inclusion retains each original right-coordinate class.**
For coefficient ring `A`, actual `F,G,r,S,m,y`, the residual class `[y]` maps
to the original joint class `[(0,y)]`, with the restricted right image already quotiented.

Source: native quotient-lift representative equation and actual right class map.
-/
theorem jointExactHomologyResidualInclusion_mk
    (y : (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) :
    jointExactHomologyResidualInclusion F G r S m (Submodule.Quotient.mk y) =
      jointExactHomologyRightClassMap F G r S m y := rfl

/-- **The actual residual inclusion kills exactly the zero residual class.**
For coefficient ring `A`, actual `F,G,r,S,m,q`, its original representative
has zero right class exactly when it lies in the proved restricted right-image kernel.

Source: actual right class-map kernel and native quotient zero criterion.
-/
theorem jointExactHomologyResidualInclusion_zero_iff
    (q : (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)) ⧸
      jointExactHomologyRightKernelImage F G r S m) :
    jointExactHomologyResidualInclusion F G r S m q = 0 ↔ q = 0 := by
  refine Quotient.inductionOn' q ?_
  intro y
  change jointExactHomologyRightClassMap F G r S m y = 0 ↔
    (Submodule.Quotient.mk y :
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)) ⧸
        jointExactHomologyRightKernelImage F G r S m) = 0
  constructor
  · intro hy
    apply Submodule.Quotient.mk_eq_zero.mpr
    rw [← jointExactHomologyRightClassMap_kernel]
    exact hy
  · intro hy
    have hm := Submodule.Quotient.mk_eq_zero.mp hy
    change y ∈ (jointExactHomologyRightClassMap F G r S m).ker
    rw [jointExactHomologyRightClassMap_kernel]
    exact hm

/-- **The actual residual quotient inclusion is injective.**
For coefficient ring `A`, actual `F,G,r,S,m`, a killed source difference has
zero residual class by the earned representative kernel criterion.

Source: actual inclusion zero criterion and native linear subtraction.
-/
theorem jointExactHomologyResidualInclusion_injective :
    Function.Injective (jointExactHomologyResidualInclusion F G r S m) := by
  intro q q' he
  apply sub_eq_zero.mp
  apply (jointExactHomologyResidualInclusion_zero_iff F G r S m _).mp
  rw [map_sub, he, sub_self]

/-- **The actual primary projection vanishes on the full original residual inclusion.**
For coefficient ring `A`, actual `F,G,r,S,m,q`, any residual representative
has zero actual left target coordinate in the original joint cokernel.

Source: actual primary right-coordinate zero and native residual quotient representatives.
-/
theorem jointExactHomologyPrimaryProjection_inclusion
    (q : (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)) ⧸
      jointExactHomologyRightKernelImage F G r S m) :
    jointExactHomologyPrimaryProjection F G r S m
        (jointExactHomologyResidualInclusion F G r S m q) =
      0 := by
  refine Quotient.inductionOn' q ?_
  intro y
  exact jointExactHomologyPrimaryProjection_right F G r S m y

/-- **The actual residual inclusion image is exactly the original primary-projection kernel.**
For coefficient ring `A`, actual `F,G,r,S,m`, a primary-zero joint class has one
local left lift; subtracting that source image gives an actual right residual representative.

Source: original primary local-lift criterion and earned actual right residual representative.
-/
theorem jointExactHomologyResidualInclusion_range :
    (jointExactHomologyResidualInclusion F G r S m).range =
      (jointExactHomologyPrimaryProjection F G r S m).ker := by
  apply Submodule.ext
  intro q
  constructor
  · rintro ⟨x, rfl⟩
    exact jointExactHomologyPrimaryProjection_inclusion F G r S m x
  · intro hq
    obtain ⟨p, hp⟩ := (jointExactHomologyLinearMap F G r S m).range.mkQ_surjective q
    have hz : jointExactHomologyPrimaryProjection F G r S m (Submodule.Quotient.mk p) = 0 := by
      rw [hp]
      exact hq
    obtain ⟨h, hh⟩ := (jointExactHomologyPrimaryProjection_zero_iff F G r S m p).mp hz
    refine ⟨Submodule.Quotient.mk (p.2 - exactCoefficientHomologyLinearMap G r S m h), ?_⟩
    exact (jointExactHomologyRightClassMap_of_lift F G r S m p h hh).trans hp

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
