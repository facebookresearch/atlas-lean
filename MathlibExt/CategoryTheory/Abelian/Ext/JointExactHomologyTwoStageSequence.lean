/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyResidualInclusion
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Ulift

/-!
# Actual two-stage joint-homology short exact sequence

The right residual quotient includes in the joint cokernel, which projects
onto the left homology cokernel. The earned inclusion-image/primary-kernel
identity gives exactness; the two arrows are mono and epi by their actual
representatives. Native ULift modules retain the independent two target
worlds. No global left surjectivity or left cycle-lifting hypothesis is used.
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

/-- **The actual residual inclusion and primary projection form a native two-stage short complex.**
For coefficient ring `A`, actual `F,G,r,S,m`, native ULift charts put the right
residual and left cokernel in the actual joint target-product module world.

Source: earned primary zero on residual inclusion and native ULift module charts.
-/
def jointExactHomologyTwoStageSequence :
    ShortComplex (ModuleCat.{max wD wE} A) :=
  let f : ULift.{wD}
      ((coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)) ⧸
        jointExactHomologyRightKernelImage F G r S m) →ₗ[A]
      (((coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
        (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) ⧸
          (jointExactHomologyLinearMap F G r S m).range) :=
    (jointExactHomologyResidualInclusion F G r S m).comp ULift.moduleEquiv.toLinearMap
  let g : (((coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) ⧸
        (jointExactHomologyLinearMap F G r S m).range) →ₗ[A]
      ULift.{wE} ((coefficientHomologyFunctor (r.map F) m).obj
        (S.map (exactCoefficientFunctor F)) ⧸ (exactCoefficientHomologyLinearMap F r S m).range) :=
    ULift.moduleEquiv.symm.toLinearMap.comp (jointExactHomologyPrimaryProjection F G r S m)
  ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change ULift.up (jointExactHomologyPrimaryProjection F G r S m
      (jointExactHomologyResidualInclusion F G r S m x.down)) = 0
    apply ULift.ext
    exact jointExactHomologyPrimaryProjection_inclusion F G r S m x.down)

/-- **The actual two-stage first arrow retains the original residual class inclusion.**
For coefficient ring `A`, actual `F,G,r,S,m,q`, its value on native `ULift.up q`
is the actual residual inclusion in the original joint homology cokernel.

Source: actual native two-stage sequence and original residual-inclusion linear chart.
-/
theorem jointExactHomologyTwoStageSequence_f_apply
    (q : (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)) ⧸
      jointExactHomologyRightKernelImage F G r S m) :
    (jointExactHomologyTwoStageSequence F G r S m).f (ULift.up q) =
      jointExactHomologyResidualInclusion F G r S m q := rfl

/-- **The actual two-stage final arrow retains the original left cokernel class.**
For coefficient ring `A`, actual `F,G,r,S,m,q`, its value is the native lift of
the actual primary projection of the original joint homology cokernel class.

Source: actual native two-stage sequence and original primary-projection linear chart.
-/
theorem jointExactHomologyTwoStageSequence_g_apply
    (q : ((coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) ⧸
        (jointExactHomologyLinearMap F G r S m).range) :
    (jointExactHomologyTwoStageSequence F G r S m).g q =
      ULift.up (jointExactHomologyPrimaryProjection F G r S m q) := rfl

/-- **The actual two-stage native short complex is exact.**
For coefficient ring `A`, actual `F,G,r,S,m`, a joint class with zero actual
left projection belongs to the proved residual inclusion image, with its original witness retained.

Source: earned residual-inclusion image/primary-kernel identity and native module exactness.
-/
theorem jointExactHomologyTwoStageSequence_exact :
    (jointExactHomologyTwoStageSequence F G r S m).Exact := by
  apply ShortComplex.moduleCat_exact_iff.mpr
  intro q hq
  have hm : q ∈ (jointExactHomologyResidualInclusion F G r S m).range := by
    rw [jointExactHomologyResidualInclusion_range]
    exact congrArg ULift.down hq
  obtain ⟨x, hx⟩ := hm
  exact ⟨ULift.up x, hx⟩

/-- **The actual two-stage first arrow is a native monomorphism.**
For coefficient ring `A`, actual `F,G,r,S,m`, its actual residual inclusion is
injective, and native ULift preserves the original residual source vector.

Source: earned residual inclusion injectivity and native ModuleCat mono criterion.
-/
theorem jointExactHomologyTwoStageSequence_mono :
    Mono (jointExactHomologyTwoStageSequence F G r S m).f := by
  apply ModuleCat.mono_iff_injective.mpr
  intro x y hxy
  apply ULift.ext
  exact jointExactHomologyResidualInclusion_injective F G r S m hxy

/-- **The actual two-stage final arrow is a native epimorphism.**
For coefficient ring `A`, actual `F,G,r,S,m`, each original left cokernel class
has an actual joint class preimage, and native ULift retains that original vector.

Source: earned primary-projection surjectivity and native ModuleCat epi criterion.
-/
theorem jointExactHomologyTwoStageSequence_epi :
    Epi (jointExactHomologyTwoStageSequence F G r S m).g := by
  apply ModuleCat.epi_iff_surjective.mpr
  intro q
  obtain ⟨x, hx⟩ := jointExactHomologyPrimaryProjection_surjective F G r S m q.down
  refine ⟨x, ?_⟩
  apply ULift.ext
  exact hx

/-- **The actual right residual, joint cokernel, and left cokernel form a native
short exact sequence.**
For coefficient ring `A`, actual `F,G,r,S,m`, all three conditions are earned
from the actual original maps; no global left-surjective or expected residual-Iso input is used.

Source: actual two-stage exactness and the proved native mono/epi arrows.
-/
theorem jointExactHomologyTwoStageSequence_shortExact :
    (jointExactHomologyTwoStageSequence F G r S m).ShortExact where
  exact := jointExactHomologyTwoStageSequence_exact F G r S m
  mono_f := jointExactHomologyTwoStageSequence_mono F G r S m
  epi_g := jointExactHomologyTwoStageSequence_epi F G r S m

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
