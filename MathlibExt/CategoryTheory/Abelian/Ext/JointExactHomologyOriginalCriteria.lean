/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyModelFunctors

/-!
# Original-cycle criteria for the actual joint quotient obstructions

The joint cokernel span has an explicit common-source cycle lifting criterion.
The relative kernel quotient vanishes exactly under simultaneous boundary
reflection, and the target span quotient vanishes exactly under shared lifting.
These are criteria on actual original cycles; neither individual surjectivity
nor an expected joint outcome is substituted for the one shared source witness.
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

/-- **Joint cokernel-span membership is lifting by one original source cycle modulo boundaries.**
For original `F,G,S,r,m,p`, membership in product boundaries plus the joint cycle
image means that one original source cycle leaves a product-boundary difference.

Source: earned original joint cokernel kernel identity and source cycle-class representatives.
-/
theorem jointExactHomologyCokernelSpan_mem_iff
    (p : coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m ×
      coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m) :
    p ∈ jointExactHomologyCokernelSpan F G r S m ↔
      ∃ z : coefficientCycles r S m,
        p - jointExactHomologyCycleMap F G r S m z ∈
          jointExactHomologyTargetBoundaries F G r S m := by
  constructor
  · intro hp
    have hk : jointExactHomologyCokernelClassMap F G r S m p = 0 := by
      change p ∈ (jointExactHomologyCokernelClassMap F G r S m).ker
      rwa [jointExactHomologyCokernelClassMap_kernel]
    obtain ⟨h, hh⟩ := (jointExactHomologyCokernelClassMap_zero_iff F G r S m p).mp hk
    obtain ⟨z, hz⟩ := coefficientCycleClass_surjective r S m h
    refine ⟨z, ?_⟩
    have he : jointExactHomologyTargetClassMap F G r S m p =
        jointExactHomologyTargetClassMap F G r S m
          (jointExactHomologyCycleMap F G r S m z) :=
      hh.symm.trans ((congrArg (jointExactHomologyLinearMap F G r S m) hz).symm.trans
        (jointExactHomologyLinearMap_class F G r S m z))
    rw [← jointExactHomologyTargetClassMap_kernel]
    change jointExactHomologyTargetClassMap F G r S m
      (p - jointExactHomologyCycleMap F G r S m z) = 0
    rw [map_sub, he, sub_self]
  · rintro ⟨z, hz⟩
    have hs := Submodule.add_mem_sup hz
      (show jointExactHomologyCycleMap F G r S m z ∈
        (jointExactHomologyCycleMap F G r S m).range from ⟨z, rfl⟩)
    simpa only [sub_add_cancel] using hs

/-- **The actual relative joint-kernel quotient is zero exactly under
original boundary reflection.**
For original `F,G,S,r,m`, its module is subsingleton iff every original cycle
whose two exact images are target boundaries already belongs to the source boundary module.

Source: native quotient zero criterion on the actual jointly killed cycles and relative boundaries.
-/
theorem jointExactHomologyKernelModel_subsingleton_iff :
    Subsingleton (jointExactHomologyKilledCycles F G r S m ⧸
      jointExactHomologyKilledBoundaries F G r S m) ↔
      ∀ z : coefficientCycles r S m,
        z ∈ jointExactHomologyKilledCycles F G r S m → z ∈ coefficientBoundaries r S m := by
  constructor
  · intro hs z hz
    letI := hs
    have hq : (Submodule.Quotient.mk (⟨z, hz⟩ : jointExactHomologyKilledCycles F G r S m) :
        jointExactHomologyKilledCycles F G r S m ⧸
          jointExactHomologyKilledBoundaries F G r S m) = 0 := Subsingleton.elim _ _
    exact Submodule.Quotient.mk_eq_zero.mp hq
  · intro href
    have hz : ∀ q : jointExactHomologyKilledCycles F G r S m ⧸
        jointExactHomologyKilledBoundaries F G r S m, q = 0 := by
      intro q
      refine Quotient.inductionOn' q ?_
      intro z
      exact Submodule.Quotient.mk_eq_zero.mpr (href z.val z.property)
    exact ⟨fun q q' => (hz q).trans (hz q').symm⟩

/-- **The actual relative joint-kernel model detects precisely joint homology injectivity.**
For original `F,G,S,r,m`, its subsingleton criterion is the earned simultaneous
cycle-boundary reflection criterion for the actual joint homology comparison.

Source: original kernel quotient reflection criterion and actual joint homology injectivity.
-/
theorem jointExactHomologyKernelModel_subsingleton_iff_injective :
    Subsingleton (jointExactHomologyKilledCycles F G r S m ⧸
      jointExactHomologyKilledBoundaries F G r S m) ↔
      Function.Injective (jointExactHomologyLinearMap F G r S m) := by
  rw [jointExactHomologyKernelModel_subsingleton_iff,
    jointExactHomologyLinearMap_injective_iff]
  rfl

/-- **The actual joint cokernel span is full exactly when all target pairs have one source lift.**
For original `F,G,S,r,m`, fullness of product boundaries plus the shared cycle
image is equivalent to surjectivity of the one actual joint homology comparison.

Source: proved common-source span criterion and original joint cycle-lifting criterion.
-/
theorem jointExactHomologyCokernelSpan_eq_top_iff :
    jointExactHomologyCokernelSpan F G r S m = ⊤ ↔
      Function.Surjective (jointExactHomologyLinearMap F G r S m) := by
  rw [jointExactHomologyLinearMap_surjective_iff]
  constructor
  · intro ht z z'
    have hp : (z, z') ∈ jointExactHomologyCokernelSpan F G r S m := by
      rw [ht]
      trivial
    obtain ⟨x, hx⟩ := (jointExactHomologyCokernelSpan_mem_iff F G r S m (z, z')).mp hp
    exact ⟨x, hx.1, hx.2⟩
  · intro hlift
    apply le_antisymm le_top
    intro p _
    obtain ⟨x, hx, hx'⟩ := hlift p.1 p.2
    exact (jointExactHomologyCokernelSpan_mem_iff F G r S m p).mpr ⟨x, hx, hx'⟩

/-- **The actual target cycle-span quotient is zero exactly under joint homology surjectivity.**
For original `F,G,S,r,m`, quotient subsingletonness is fullness of the actual
span, which requires one shared source lift for each target pair.

Source: native quotient zero criterion and the earned original joint span-fullness theorem.
-/
theorem jointExactHomologyCokernelModel_subsingleton_iff :
    Subsingleton ((coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m ×
      coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m) ⧸
        jointExactHomologyCokernelSpan F G r S m) ↔
      Function.Surjective (jointExactHomologyLinearMap F G r S m) := by
  rw [← jointExactHomologyCokernelSpan_eq_top_iff]
  constructor
  · intro hs
    letI := hs
    apply le_antisymm le_top
    intro p _
    have hp : (Submodule.Quotient.mk p :
        (coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m ×
          coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m) ⧸
            jointExactHomologyCokernelSpan F G r S m) = 0 := Subsingleton.elim _ _
    exact Submodule.Quotient.mk_eq_zero.mp hp
  · intro ht
    have hz : ∀ q : (coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m ×
        coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m) ⧸
          jointExactHomologyCokernelSpan F G r S m, q = 0 := by
      intro q
      refine Quotient.inductionOn' q ?_
      intro p
      apply Submodule.Quotient.mk_eq_zero.mpr
      rw [ht]
      trivial
    exact ⟨fun q q' => (hz q).trans (hz q').symm⟩

/-- **A target pair with no shared source cycle lift has a nonzero actual joint quotient class.**
For original `F,G,S,r,m,p`, failure of every common-source lift modulo the actual
product boundary module proves nonzero in the original cycle-span quotient.

Source: earned common-source span membership and native quotient zero criterion.
-/
theorem jointExactHomologyCokernelClass_nonzero_of_no_lift
    (p : coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m ×
      coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m)
    (hp : ∀ z : coefficientCycles r S m,
      p - jointExactHomologyCycleMap F G r S m z ∉
        jointExactHomologyTargetBoundaries F G r S m) :
    (Submodule.Quotient.mk p :
      (coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m ×
        coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m) ⧸
          jointExactHomologyCokernelSpan F G r S m) ≠ 0 := by
  intro he
  obtain ⟨z, hz⟩ := (jointExactHomologyCokernelSpan_mem_iff F G r S m p).mp
    (Submodule.Quotient.mk_eq_zero.mp he)
  exact hp z hz

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
