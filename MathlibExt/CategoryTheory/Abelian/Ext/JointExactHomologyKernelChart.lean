/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyCycleLifting
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Actual joint exact-homology kernel cycle quotient

Original cycles whose two actual exact images are target boundaries form the
native joint killed-cycle submodule. Their source class map is onto the full
joint homology kernel and has exactly the relative original source boundary
kernel. Native quotient-by-kernel equivalence therefore gives the actual joint
kernel chart, with no kernel result supplied as a premise.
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

/-- **Actual jointly killed source cycles form the original target-boundary preimage.**
For original `F,G,S,r,m`, the native submodule is the preimage of
`B_D(FS)×B_E(GS)` under the two actual exact cycle maps.

Source: actual joint cycle map and original target product boundary module.
-/
def jointExactHomologyKilledCycles : Submodule A (coefficientCycles r S m) :=
  (jointExactHomologyTargetBoundaries F G r S m).comap (jointExactHomologyCycleMap F G r S m)

/-- **The actual relative joint boundaries retain the original source boundary predicate.**
For original `F,G,S,r,m`, the submodule inside the joint killed cycles consists
of those original source cycles whose underlying vector belongs to `B_C(S)`.

Source: native relative comap of the actual original source boundary module.
-/
def jointExactHomologyKilledBoundaries : Submodule A (jointExactHomologyKilledCycles F G r S m) :=
  (coefficientBoundaries r S m).comap (jointExactHomologyKilledCycles F G r S m).subtype

/-- **The actual source class map corestricts to the full joint exact-homology kernel.**
For original `F,G,S,r,m`, a jointly killed cycle maps to its original source
homology class in `ker(F_H,G_H)`, by the earned simultaneous boundary criterion.

Source: actual source class map and proved joint exact class-zero criterion.
-/
def jointExactHomologyKilledClassMap : jointExactHomologyKilledCycles F G r S m →ₗ[A]
    (jointExactHomologyLinearMap F G r S m).ker :=
  LinearMap.codRestrict _
    ((coefficientCycleClass r S m).hom.comp (jointExactHomologyKilledCycles F G r S m).subtype)
    (fun z => (jointExactHomologyLinearMap_class_zero_iff F G r S m z.val).mpr z.property)

/-- **The actual joint killed-class map is onto the full native joint homology kernel.**
For original `F,G,S,r,m`, each native kernel vector has an original source cycle
representative, and its actual joint zero condition proves both target boundary memberships.

Source: earned original source cycle-class surjectivity and actual joint boundary criterion.
-/
theorem jointExactHomologyKilledClassMap_surjective :
    Function.Surjective (jointExactHomologyKilledClassMap F G r S m) := by
  intro h
  obtain ⟨z, hz⟩ := coefficientCycleClass_surjective r S m h.val
  have hk : z ∈ jointExactHomologyKilledCycles F G r S m := by
    apply (jointExactHomologyLinearMap_class_zero_iff F G r S m z).mp
    rw [hz]
    exact h.property
  refine ⟨⟨z, hk⟩, ?_⟩
  apply Subtype.ext
  exact hz

/-- **The actual joint killed-class map kernel is exactly the relative original boundary module.**
For original `F,G,S,r,m`, a jointly killed cycle has zero source class precisely
when its underlying original source cycle belongs to `B_C(S)`.

Source: the earned original source cycle-class zero criterion.
-/
theorem jointExactHomologyKilledClassMap_kernel :
    (jointExactHomologyKilledClassMap F G r S m).ker =
      jointExactHomologyKilledBoundaries F G r S m := by
  apply Submodule.ext
  intro z
  change jointExactHomologyKilledClassMap F G r S m z = 0 ↔
    z.val ∈ coefficientBoundaries r S m
  constructor
  · intro h
    exact (coefficientCycleClass_zero_iff r S m z.val).mp (congrArg Subtype.val h)
  · intro hz
    apply Subtype.ext
    exact (coefficientCycleClass_zero_iff r S m z.val).mpr hz

/-- **The actual joint kernel has its original relative cycle-quotient chart.**
For original `F,G,S,r,m`, joint killed cycles modulo original relative source
boundaries are linearly equivalent to the full native kernel of `(F_H,G_H)`.

Source: the earned surjective class map and native quotient-kernel equivalence.
-/
def jointExactHomologyKernelEquiv :
    (jointExactHomologyKilledCycles F G r S m ⧸
      jointExactHomologyKilledBoundaries F G r S m) ≃ₗ[A]
    (jointExactHomologyLinearMap F G r S m).ker :=
  (Submodule.quotEquivOfEq _ _ (jointExactHomologyKilledClassMap_kernel F G r S m).symm).trans
    ((jointExactHomologyKilledClassMap F G r S m).quotKerEquivOfSurjective
      (jointExactHomologyKilledClassMap_surjective F G r S m))

/-- **The actual joint kernel quotient chart retains each original source killed class.**
For original `F,G,S,r,m` and jointly killed cycle `z`, its quotient class maps to
the native joint-kernel vector whose original source homology value is `[z.val]`.

Source: native quotient equivalence representatives of the actual original class map.
-/
theorem jointExactHomologyKernelEquiv_mk (z : jointExactHomologyKilledCycles F G r S m) :
    jointExactHomologyKernelEquiv F G r S m (Submodule.Quotient.mk z) =
      jointExactHomologyKilledClassMap F G r S m z := by
  simp only [jointExactHomologyKernelEquiv, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
