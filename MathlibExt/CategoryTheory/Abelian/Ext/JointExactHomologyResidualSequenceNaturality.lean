/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyResidualComparisonNaturality
public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyModelFunctors

/-!
# Actual residual exact-sequence maps in the native common world

An original complex map transports the source homology, the two target
homology coordinates, and the earned residual quotient. The two native short
complex squares follow from actual joint comparison and obstruction
naturality. Native ULift charts retain all three original independent worlds,
and the sequence maps satisfy original identity and ordered composition.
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
  (hliftS : ∀ z : coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m,
    ∃ x : coefficientCycles r S m,
      z - exactCoefficientCycleLinearMap F r S m x ∈
        coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m)
  (hliftT : ∀ z : coefficientCycles (r.map F) (T.map (exactCoefficientFunctor F)) m,
    ∃ x : coefficientCycles r T m,
      z - exactCoefficientCycleLinearMap F r T m x ∈
        coefficientBoundaries (r.map F) (T.map (exactCoefficientFunctor F)) m)

/-- **Original complex maps give actual native maps of the earned residual exact sequences.**
For coefficient ring `A`, actual `F,G,r,b:S→T,m` and displayed original left
cycle lifts, the three arrows are native ULift charts of the actual original homology maps.

Source: earned joint and residual-obstruction naturality and native short-complex Hom squares.
-/
def jointExactHomologyResidualSequenceMap :
    jointExactHomologyResidualSequence F G r S m hliftS ⟶
      jointExactHomologyResidualSequence F G r T m hliftT where
  τ₁ := ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp
    (((coefficientHomologyFunctor r m).map b).hom.comp ULift.moduleEquiv.toLinearMap))
  τ₂ := ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp
    ((jointExactHomologyTargetMap F G r b m).comp ULift.moduleEquiv.toLinearMap))
  τ₃ := ModuleCat.ofHom (ULift.moduleEquiv.symm.toLinearMap.comp
    ((jointExactHomologyResidualMap F G r b m).comp ULift.moduleEquiv.toLinearMap))
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro h
    apply ULift.ext
    exact jointExactHomologyLinearMap_naturality F G r b m h.down
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    apply ULift.ext
    exact jointExactHomologyLiftObstruction_naturality F G r b m hliftS hliftT p.down

/-- **The actual residual-sequence source arrow retains original source homology transport.**
For coefficient ring `A`, actual `F,G,r,b:S→T,m,hliftS,hliftT,h`, its native
ULift value is the actual original `H_C(b)` image of the source vector.

Source: actual original source homology map and native ULift linear chart.
-/
theorem jointExactHomologyResidualSequenceMap_first
    (h : (coefficientHomologyFunctor r m).obj S) :
    (jointExactHomologyResidualSequenceMap F G r b m hliftS hliftT).τ₁ (ULift.up h) =
      ULift.up (((coefficientHomologyFunctor r m).map b).hom h) := rfl

/-- **The actual residual-sequence middle arrow retains the original product target homology map.**
For coefficient ring `A`, actual `F,G,r,b:S→T,m,hliftS,hliftT,p`, its native
ULift value is the actual original two-target homology map of the same target pair.

Source: actual joint target homology map and native ULift linear chart.
-/
theorem jointExactHomologyResidualSequenceMap_middle
    (p : (coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) :
    (jointExactHomologyResidualSequenceMap F G r b m hliftS hliftT).τ₂ (ULift.up p) =
      ULift.up (jointExactHomologyTargetMap F G r b m p) := rfl

/-- **The actual residual-sequence final arrow retains the original right residual quotient map.**
For coefficient ring `A`, actual `F,G,r,b:S→T,m,hliftS,hliftT,q`, its native
ULift value is the original residual quotient map of the actual right target class.

Source: earned original residual quotient transport and native ULift linear chart.
-/
theorem jointExactHomologyResidualSequenceMap_last
    (q : (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)) ⧸
      jointExactHomologyRightKernelImage F G r S m) :
    (jointExactHomologyResidualSequenceMap F G r b m hliftS hliftT).τ₃ (ULift.up q) =
      ULift.up (jointExactHomologyResidualMap F G r b m q) := rfl

/-- **The actual residual exact-sequence map retains the original identity.**
For coefficient ring `A`, actual `F,G,r,S,m,hliftS`, each of the three native
ULift coordinates is the identity of its original homology or residual quotient vector.

Source: native source/target functor identities and original quotient representatives.
-/
theorem jointExactHomologyResidualSequenceMap_id :
    jointExactHomologyResidualSequenceMap F G r (𝟙 S) m hliftS hliftS =
      𝟙 (jointExactHomologyResidualSequence F G r S m hliftS) := by
  apply ShortComplex.hom_ext
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro h
    apply ULift.ext
    change ((coefficientHomologyFunctor r m).map (𝟙 S)).hom h.down = h.down
    rw [Functor.map_id] <;> rfl
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    apply ULift.ext
    exact jointExactHomologyTargetMap_id F G r m S p.down
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    apply ULift.ext
    change jointExactHomologyResidualMap F G r (𝟙 S) m q.down = q.down
    refine Quotient.inductionOn' q.down ?_
    intro y
    change Submodule.Quotient.mk
      (((coefficientHomologyFunctor (r.map G) m).map
        ((exactCoefficientFunctor G).mapShortComplex.map (𝟙 S))).hom y) = Submodule.Quotient.mk y
    rw [Functor.map_id, Functor.map_id] <;> rfl

/-- **The actual residual exact-sequence maps retain original ordered composition.**
For coefficient ring `A`, actual `F,G,r,b:S→T,c:T→U,m` and original left cycle
lifts at all three complexes, the two native sequence routes retain the same original maps.

Source: actual source/target functor composition and native residual quotient representatives.
-/
theorem jointExactHomologyResidualSequenceMap_comp
    {U : ShortComplex (CoefficientObstructionDiagram C A)} (c : T ⟶ U)
    (hliftU : ∀ z : coefficientCycles (r.map F) (U.map (exactCoefficientFunctor F)) m,
      ∃ x : coefficientCycles r U m,
        z - exactCoefficientCycleLinearMap F r U m x ∈
          coefficientBoundaries (r.map F) (U.map (exactCoefficientFunctor F)) m) :
    jointExactHomologyResidualSequenceMap F G r (b ≫ c) m hliftS hliftU =
      jointExactHomologyResidualSequenceMap F G r b m hliftS hliftT ≫
        jointExactHomologyResidualSequenceMap F G r c m hliftT hliftU := by
  apply ShortComplex.hom_ext
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro h
    apply ULift.ext
    change ((coefficientHomologyFunctor r m).map (b ≫ c)).hom h.down =
      ((coefficientHomologyFunctor r m).map c).hom
        (((coefficientHomologyFunctor r m).map b).hom h.down)
    rw [Functor.map_comp] <;> rfl
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    apply ULift.ext
    exact jointExactHomologyTargetMap_comp F G r m b c p.down
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    apply ULift.ext
    change jointExactHomologyResidualMap F G r (b ≫ c) m q.down =
      jointExactHomologyResidualMap F G r c m (jointExactHomologyResidualMap F G r b m q.down)
    refine Quotient.inductionOn' q.down ?_
    intro y
    change Submodule.Quotient.mk
      (((coefficientHomologyFunctor (r.map G) m).map
        ((exactCoefficientFunctor G).mapShortComplex.map (b ≫ c))).hom y) =
      Submodule.Quotient.mk (((coefficientHomologyFunctor (r.map G) m).map
        ((exactCoefficientFunctor G).mapShortComplex.map c)).hom
          (((coefficientHomologyFunctor (r.map G) m).map
            ((exactCoefficientFunctor G).mapShortComplex.map b)).hom y))
    rw [Functor.map_comp, Functor.map_comp] <;> rfl

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
