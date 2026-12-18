/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyResidualNaturality

/-!
# Original-map naturality of the earned residual comparison

With original left target-cycle lifts at the two actual complexes, their
earned residual quotient charts commute with the original joint quotient map.
The inverse square follows from injectivity of the proved chart, giving
residual-obstruction naturality on original target pairs and actual cycle
classes. No naturality square is assumed as comparison data.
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

/-- **The earned residual quotient charts commute with original joint quotient maps.**
For coefficient ring `A`, actual `F,G,r,b:S→T,m` and displayed left cycle lifts
at `S,T`, the two routes agree on each original residual right vector representative.

Source: actual right-coordinate class naturality and earned residual quotient chart representatives.
-/
theorem jointExactHomologyResidualEquiv_naturality
    (q : (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G)) ⧸
      jointExactHomologyRightKernelImage F G r S m) :
    jointExactHomologyResidualEquiv F G r T m hliftT (jointExactHomologyResidualMap F G r b m q) =
      jointExactHomologyCokernelMap F G r b m
        (jointExactHomologyResidualEquiv F G r S m hliftS q) := by
  refine Quotient.inductionOn' q ?_
  intro y
  change jointExactHomologyResidualEquiv F G r T m hliftT
    (Submodule.Quotient.mk (((coefficientHomologyFunctor (r.map G) m).map
      ((exactCoefficientFunctor G).mapShortComplex.map b)).hom y)) = _
  rw [jointExactHomologyResidualEquiv_mk, jointExactHomologyResidualEquiv_mk]
  exact (jointExactHomologyRightClassMap_naturality F G r b m y).symm

/-- **The inverse earned residual charts retain original joint quotient naturality.**
For coefficient ring `A`, actual `F,G,r,b:S→T,m` and displayed left cycle lifts,
the original joint cokernel class has the same residual image along both actual inverse routes.

Source: earned forward residual-chart naturality and injectivity of its actual linear equivalence.
-/
theorem jointExactHomologyResidualEquiv_symm_naturality
    (q : ((coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) ⧸
        (jointExactHomologyLinearMap F G r S m).range) :
    (jointExactHomologyResidualEquiv F G r T m hliftT).symm
        (jointExactHomologyCokernelMap F G r b m q) =
      jointExactHomologyResidualMap F G r b m
        ((jointExactHomologyResidualEquiv F G r S m hliftS).symm q) := by
  apply (jointExactHomologyResidualEquiv F G r T m hliftT).injective
  rw [LinearEquiv.apply_symm_apply,
    jointExactHomologyResidualEquiv_naturality F G r b m hliftS hliftT,
    LinearEquiv.apply_symm_apply]

/-- **The actual residual obstruction is natural for original complex maps.**
For coefficient ring `A`, actual `F,G,r,b:S→T,m` and displayed left cycle lifts,
the residual obstruction of the actual product target image is original residual quotient transport.

Source: earned inverse residual-chart naturality and native actual joint quotient projection.
-/
theorem jointExactHomologyLiftObstruction_naturality
    (p : (coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) :
    jointExactHomologyLiftObstruction F G r T m hliftT
        (jointExactHomologyTargetMap F G r b m p) =
      jointExactHomologyResidualMap F G r b m
        (jointExactHomologyLiftObstruction F G r S m hliftS p) := by
  exact jointExactHomologyResidualEquiv_symm_naturality F G r b m hliftS hliftT
    ((jointExactHomologyLinearMap F G r S m).range.mkQ p)

/-- **The actual residual class-boundary formula retains original target cycle transport.**
For coefficient ring `A`, actual `F,G,r,b:S→T,m` and displayed left cycle lifts,
the residual class of an actual target cycle pair follows its original product cycle map.

Source: actual residual-obstruction naturality and original target product cycle-class square.
-/
theorem jointExactHomologyLiftObstruction_cycle_naturality
    (p : coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m ×
      coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m) :
    jointExactHomologyResidualMap F G r b m
        (jointExactHomologyLiftObstruction F G r S m hliftS
          (jointExactHomologyTargetClassMap F G r S m p)) =
      jointExactHomologyLiftObstruction F G r T m hliftT
        (jointExactHomologyTargetClassMap F G r T m
          (jointExactHomologyTargetCycleMap F G r b m p)) := by
  rw [← jointExactHomologyLiftObstruction_naturality F G r b m hliftS hliftT,
    jointExactHomologyTargetClassMap_naturality]

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
