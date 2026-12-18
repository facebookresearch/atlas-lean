/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyResidualCycleBoundary
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Ulift

/-!
# Actual independent-world joint residual exact sequence

The actual joint homology map and earned residual obstruction form an exact
module short complex. Native ULift module charts place the three original
carriers in one category while preserving the independent source and two
target Ext worlds. Exactness and the final epimorphism are proved from actual
original common-source witnesses and residual quotient representatives.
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
  (hlift : ∀ z : coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m,
    ∃ x : coefficientCycles r S m,
      z - exactCoefficientCycleLinearMap F r S m x ∈
        coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m)

/-- **The actual joint map and earned residual obstruction give a native module short complex.**
For coefficient ring `A`, actual `F,G,r,S,m,hlift`, native ULift charts preserve
the independent Ext worlds of the source, product target, and right residual quotient.

Source: actual joint image-zero criterion, earned residual obstruction, and native ULift modules.
-/
def jointExactHomologyResidualSequence :
    ShortComplex (ModuleCat.{max wC (max wD wE)} A) :=
  let f : ULift.{max wD wE} ((coefficientHomologyFunctor r m).obj S) →ₗ[A]
      ULift.{wC}
        ((coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
          (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) :=
    ULift.moduleEquiv.symm.toLinearMap.comp
      ((jointExactHomologyLinearMap F G r S m).comp ULift.moduleEquiv.toLinearMap)
  let g : ULift.{wC}
      ((coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
        (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) →ₗ[A]
      ULift.{max wC wD}
        ((coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)) ⧸
          jointExactHomologyRightKernelImage F G r S m) :=
    ULift.moduleEquiv.symm.toLinearMap.comp
      ((jointExactHomologyLiftObstruction F G r S m hlift).comp ULift.moduleEquiv.toLinearMap)
  ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro h
    change ULift.up (jointExactHomologyLiftObstruction F G r S m hlift
      (jointExactHomologyLinearMap F G r S m h.down)) = 0
    apply ULift.ext
    exact (jointExactHomologyLiftObstruction_zero_iff F G r S m hlift _).mpr
      ⟨h.down, rfl, rfl⟩)

/-- **The actual common-world first arrow retains the original two exact homology coordinates.**
For coefficient ring `A`, actual `F,G,r,S,m,hlift,h`, its value on native `ULift.up h`
is the native lift of the actual original joint homology image.

Source: native ULift linear-map charts in the actual residual short complex.
-/
theorem jointExactHomologyResidualSequence_f_apply
    (h : (coefficientHomologyFunctor r m).obj S) :
    (jointExactHomologyResidualSequence F G r S m hlift).f (ULift.up h) =
      ULift.up (jointExactHomologyLinearMap F G r S m h) := rfl

/-- **The actual common-world second arrow retains the earned original residual class.**
For coefficient ring `A`, actual `F,G,r,S,m,hlift,p`, its value on native `ULift.up p`
is the native lift of the original earned residual common-source obstruction.

Source: native ULift linear-map charts in the actual residual short complex.
-/
theorem jointExactHomologyResidualSequence_g_apply
    (p : (coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) :
    (jointExactHomologyResidualSequence F G r S m hlift).g (ULift.up p) =
      ULift.up (jointExactHomologyLiftObstruction F G r S m hlift p) := rfl

/-- **The actual independent-world residual short complex is exact.**
For coefficient ring `A`, actual `F,G,r,S,m,hlift`, every original product vector
killed by the residual obstruction has one source homology lift; native ULift retains that witness.

Source: actual residual common-source criterion and native module short-complex exactness.
-/
theorem jointExactHomologyResidualSequence_exact :
    (jointExactHomologyResidualSequence F G r S m hlift).Exact := by
  apply ShortComplex.moduleCat_exact_iff.mpr
  intro p hp
  have hz : jointExactHomologyLiftObstruction F G r S m hlift p.down = 0 :=
    congrArg ULift.down hp
  obtain ⟨h, hf, hg⟩ := (jointExactHomologyLiftObstruction_zero_iff F G r S m hlift _).mp hz
  refine ⟨ULift.up h, ?_⟩
  apply ULift.ext
  exact Prod.ext hf hg

/-- **The actual residual short complex ends in a native epimorphism.**
For coefficient ring `A`, actual `F,G,r,S,m,hlift`, each residual quotient vector
has an actual target-pair preimage; native ULift preserves that original surjective witness.

Source: earned residual-obstruction surjectivity and native ModuleCat epimorphism criterion.
-/
theorem jointExactHomologyResidualSequence_epi :
    Epi (jointExactHomologyResidualSequence F G r S m hlift).g := by
  apply ModuleCat.epi_iff_surjective.mpr
  intro q
  obtain ⟨p, hp⟩ := jointExactHomologyLiftObstruction_surjective F G r S m hlift q.down
  refine ⟨ULift.up p, ?_⟩
  apply ULift.ext
  exact hp

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
