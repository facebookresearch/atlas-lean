/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyKernelChart

/-!
# Actual joint exact-homology cokernel cycle quotient

The actual joint target class map followed by the original homology-image
quotient is surjective. Its kernel is exactly the original product boundaries
plus the image of one shared source cycle. Native quotient-by-kernel equivalence
gives the actual joint cokernel model, without independent-lift or outcome assumptions.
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

/-- **The joint target cycle span retains product boundaries and the one original cycle image.**
For original `F,G,S,r,m`, the native submodule is
\(W_{F,G}=B_D(FS)\times B_E(GS)+\operatorname{range}(F_Z,G_Z)\).

Source: actual joint target boundary module and the original joint exact cycle map.
-/
def jointExactHomologyCokernelSpan : Submodule A
    (coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m ×
      coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m) :=
  jointExactHomologyTargetBoundaries F G r S m ⊔ (jointExactHomologyCycleMap F G r S m).range

/-- **Actual joint target cycle pairs map to the native joint homology-image quotient.**
For original `F,G,S,r,m`, the map sends a target cycle pair to its actual target
homology class modulo the native range of the original joint comparison.

Source: actual joint target class map and native quotient by the original homology image.
-/
def jointExactHomologyCokernelClassMap :
    (coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m ×
      coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m) →ₗ[A]
    (((coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) ⧸
        (jointExactHomologyLinearMap F G r S m).range) :=
  (jointExactHomologyLinearMap F G r S m).range.mkQ.comp
    (jointExactHomologyTargetClassMap F G r S m)

/-- **The actual joint cokernel class is zero exactly when its target class
has a shared source image.**
For original `F,G,S,r,m,p`, zero is membership of the actual target homology pair
in the original joint comparison range, not two independently chosen source images.

Source: native quotient zero criterion for the actual original joint homology range.
-/
theorem jointExactHomologyCokernelClassMap_zero_iff
    (p : coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m ×
      coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m) :
    jointExactHomologyCokernelClassMap F G r S m p = 0 ↔
      jointExactHomologyTargetClassMap F G r S m p ∈
        (jointExactHomologyLinearMap F G r S m).range :=
  Submodule.Quotient.mk_eq_zero

/-- **Every actual joint cokernel quotient vector has an original target
cycle-pair representative.**
For original `F,G,S,r,m`, native image-quotient surjectivity and the two actual
target cycle-class surjections give surjectivity of the joint cokernel class map.

Source: earned original joint target class representatives and native quotient surjectivity.
-/
theorem jointExactHomologyCokernelClassMap_surjective :
    Function.Surjective (jointExactHomologyCokernelClassMap F G r S m) := by
  intro h
  obtain ⟨h', hh'⟩ := (jointExactHomologyLinearMap F G r S m).range.mkQ_surjective h
  obtain ⟨p, hp⟩ := jointExactHomologyTargetClassMap_surjective F G r S m h'
  exact ⟨p, (congrArg (jointExactHomologyLinearMap F G r S m).range.mkQ hp).trans hh'⟩

/-- **Actual original joint boundaries and shared cycle images have zero cokernel class.**
For original `F,G,S,r,m`, the original span `W_{F,G}` belongs to the actual
joint cokernel class-map kernel.

Source: native original joint class kernel and exact source class-image formula.
-/
theorem jointExactHomologyCokernelSpan_le_kernel :
    jointExactHomologyCokernelSpan F G r S m ≤
      (jointExactHomologyCokernelClassMap F G r S m).ker := by
  apply sup_le
  · intro p hp
    have hk : jointExactHomologyTargetClassMap F G r S m p = 0 := by
      change p ∈ (jointExactHomologyTargetClassMap F G r S m).ker
      rwa [jointExactHomologyTargetClassMap_kernel]
    change (jointExactHomologyLinearMap F G r S m).range.mkQ
      (jointExactHomologyTargetClassMap F G r S m p) = 0
    rw [hk, map_zero]
  · rintro p ⟨z, rfl⟩
    apply (jointExactHomologyCokernelClassMap_zero_iff F G r S m _).mpr
    exact ⟨(coefficientCycleClass r S m).hom z,
      jointExactHomologyLinearMap_class F G r S m z⟩

/-- **The actual joint cokernel class-map kernel is the original
product-boundary/shared-image span.**
For original `F,G,S,r,m`, an actual range witness has one source homology vector,
then one original source cycle. The difference of target cycle pairs has zero
actual class and hence belongs to the original product boundary module.

Source: earned original class representatives and actual native joint class-kernel equality.
-/
theorem jointExactHomologyCokernelClassMap_kernel :
    (jointExactHomologyCokernelClassMap F G r S m).ker =
      jointExactHomologyCokernelSpan F G r S m := by
  apply Submodule.ext
  intro p
  constructor
  · intro hp
    obtain ⟨h, hh⟩ := (jointExactHomologyCokernelClassMap_zero_iff F G r S m p).mp hp
    obtain ⟨z, hz⟩ := coefficientCycleClass_surjective r S m h
    have he : jointExactHomologyTargetClassMap F G r S m p =
        jointExactHomologyTargetClassMap F G r S m (jointExactHomologyCycleMap F G r S m z) :=
      hh.symm.trans ((congrArg (jointExactHomologyLinearMap F G r S m) hz).symm.trans
        (jointExactHomologyLinearMap_class F G r S m z))
    have hk : p - jointExactHomologyCycleMap F G r S m z ∈
        jointExactHomologyTargetBoundaries F G r S m := by
      rw [← jointExactHomologyTargetClassMap_kernel]
      change jointExactHomologyTargetClassMap F G r S m
        (p - jointExactHomologyCycleMap F G r S m z) = 0
      rw [map_sub, he, sub_self]
    have hs := Submodule.add_mem_sup hk
      (show jointExactHomologyCycleMap F G r S m z ∈
        (jointExactHomologyCycleMap F G r S m).range from ⟨z, rfl⟩)
    simpa only [sub_add_cancel] using hs
  · exact jointExactHomologyCokernelSpan_le_kernel F G r S m

/-- **The original joint target cycle-span quotient is the actual native
joint homology cokernel quotient.**
For original `F,G,S,r,m`, quotienting target cycle pairs by product boundaries
and the one shared exact source image gives the actual target homology-image quotient.

Source: native equal-submodule quotient and the earned surjective original cokernel class map.
-/
def jointExactHomologyCokernelEquiv :
    ((coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m ×
      coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m) ⧸
        jointExactHomologyCokernelSpan F G r S m) ≃ₗ[A]
    (((coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) ⧸
        (jointExactHomologyLinearMap F G r S m).range) :=
  (Submodule.quotEquivOfEq _ _ (jointExactHomologyCokernelClassMap_kernel F G r S m).symm).trans
    ((jointExactHomologyCokernelClassMap F G r S m).quotKerEquivOfSurjective
      (jointExactHomologyCokernelClassMap_surjective F G r S m))

/-- **The actual joint cokernel quotient chart retains each original target cycle-pair class.**
For original `F,G,S,r,m,p`, `[p]` maps to the actual target homology class of `p`
modulo the one native joint exact homology image.

Source: native original quotient equivalence representative equations.
-/
theorem jointExactHomologyCokernelEquiv_mk
    (p : coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m ×
      coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m) :
    jointExactHomologyCokernelEquiv F G r S m (Submodule.Quotient.mk p) =
      jointExactHomologyCokernelClassMap F G r S m p := by
  simp only [jointExactHomologyCokernelEquiv, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
