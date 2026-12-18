/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactMappedHomologyCycleModels
public import MathlibExt.CategoryTheory.Abelian.Ext.MappedCoefficientImageNaturality

/-!
# Original-square coherence of exact homology kernel/image/cokernel models

An original commuting coefficient-complex square maps to its actual exact square.
The exact cycle-map naturality law then proves the two paths on killed-cycle,
cycle-image and target-span quotients agree. Every boundary/image containment is
the already-earned original model map; no model square is supplied as input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe uC vC wC uD vD wD uA

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {A : Type uA} [Ring A]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  {X Y : C} (r : Retract X Y) (m : ℕ)

private theorem exactCoefficientComplex_square
    {S T S' T' : ShortComplex (CoefficientObstructionDiagram C A)}
    (b : S ⟶ T) (b' : S' ⟶ T') (u : S ⟶ S') (v : T ⟶ T') (h : b ≫ v = u ≫ b') :
    (exactCoefficientFunctor F).mapShortComplex.map b ≫
        (exactCoefficientFunctor F).mapShortComplex.map v =
      (exactCoefficientFunctor F).mapShortComplex.map u ≫
        (exactCoefficientFunctor F).mapShortComplex.map b' := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact (exactCoefficientFunctor F).mapShortComplex.congr_map h

variable {S T S' T' : ShortComplex (CoefficientObstructionDiagram C A)}
  (b : S ⟶ T) (b' : S' ⟶ T') (u : S ⟶ S') (v : T ⟶ T') (h : b ≫ v = u ≫ b')

/-- **The actual exact kernel-model transport commutes with the original complex square.**
For original `F,b,b',u,v,h,r,m`, the source-square quotient map followed by exact
kernel-model transport equals exact transport followed by the actual mapped-square quotient.

Source: earned original killed-cycle representatives and actual exact cycle-map naturality.
-/
theorem exactMappedKernelModelMap_square
    (z : coefficientKilledCycles r b m ⧸ coefficientKilledBoundaries r b m) :
    exactMappedKernelModelMap F r b' m (coefficientKernelQuotientSquareMap r m b b' u v h z) =
      coefficientKernelQuotientSquareMap (r.map F) m
        ((exactCoefficientFunctor F).mapShortComplex.map b)
        ((exactCoefficientFunctor F).mapShortComplex.map b')
        ((exactCoefficientFunctor F).mapShortComplex.map u)
        ((exactCoefficientFunctor F).mapShortComplex.map v)
        (exactCoefficientComplex_square F b b' u v h) (exactMappedKernelModelMap F r b m z) := by
  refine Quotient.inductionOn' z ?_
  intro x
  change Submodule.Quotient.mk (exactMappedKilledCycleMap F r b' m
      (coefficientKilledCycleSquareMap r m b b' u v h x)) =
    Submodule.Quotient.mk (coefficientKilledCycleSquareMap (r.map F) m
      ((exactCoefficientFunctor F).mapShortComplex.map b)
      ((exactCoefficientFunctor F).mapShortComplex.map b')
      ((exactCoefficientFunctor F).mapShortComplex.map u)
      ((exactCoefficientFunctor F).mapShortComplex.map v)
      (exactCoefficientComplex_square F b b' u v h) (exactMappedKilledCycleMap F r b m x))
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  exact exactCoefficientCycleLinearMap_naturality F r u m x.val

/-- **The actual exact cokernel-model transport commutes with the original complex square.**
For original square data, the two actual target-span quotient paths agree on every
original target-cycle representative, by exact cycle-map naturality of `v`.

Source: earned original target-cycle quotient maps and actual exact target-cycle naturality.
-/
theorem exactMappedCokernelModelMap_square
    (z : coefficientCycles r T m ⧸ coefficientCokernelSpan r b m) :
    exactMappedCokernelModelMap F r b' m
        (coefficientCokernelQuotientSquareMap r m b b' u v h z) =
      coefficientCokernelQuotientSquareMap (r.map F) m
        ((exactCoefficientFunctor F).mapShortComplex.map b)
        ((exactCoefficientFunctor F).mapShortComplex.map b')
        ((exactCoefficientFunctor F).mapShortComplex.map u)
        ((exactCoefficientFunctor F).mapShortComplex.map v)
        (exactCoefficientComplex_square F b b' u v h) (exactMappedCokernelModelMap F r b m z) := by
  refine Quotient.inductionOn' z ?_
  intro x
  change Submodule.Quotient.mk (exactCoefficientCycleLinearMap F r T' m
      ((coefficientCycleMap r v m).hom x)) =
    Submodule.Quotient.mk ((coefficientCycleMap (r.map F)
      ((exactCoefficientFunctor F).mapShortComplex.map v) m).hom
      (exactCoefficientCycleLinearMap F r T m x))
  exact congrArg Submodule.Quotient.mk (exactCoefficientCycleLinearMap_naturality F r v m x)

/-- **The actual exact image-model transport commutes with the original complex square.**
For original square data, the two actual image-cycle relative quotient paths agree,
with the native original target-cycle image and boundary predicates preserved.

Source: earned original cycle-image quotient representatives and exact cycle naturality.
-/
theorem exactMappedImageModelMap_square
    (z : coefficientImageCycles r b m ⧸ coefficientImageBoundaries r b m) :
    exactMappedImageModelMap F r b' m (coefficientImageQuotientSquareMap r m b b' u v h z) =
      coefficientImageQuotientSquareMap (r.map F) m
        ((exactCoefficientFunctor F).mapShortComplex.map b)
        ((exactCoefficientFunctor F).mapShortComplex.map b')
        ((exactCoefficientFunctor F).mapShortComplex.map u)
        ((exactCoefficientFunctor F).mapShortComplex.map v)
        (exactCoefficientComplex_square F b b' u v h) (exactMappedImageModelMap F r b m z) := by
  refine Quotient.inductionOn' z ?_
  intro x
  change Submodule.Quotient.mk (exactMappedImageCycleMap F r b' m
      (coefficientImageCycleSquareMap r m b b' u v h x)) =
    Submodule.Quotient.mk (coefficientImageCycleSquareMap (r.map F) m
      ((exactCoefficientFunctor F).mapShortComplex.map b)
      ((exactCoefficientFunctor F).mapShortComplex.map b')
      ((exactCoefficientFunctor F).mapShortComplex.map u)
      ((exactCoefficientFunctor F).mapShortComplex.map v)
      (exactCoefficientComplex_square F b b' u v h) (exactMappedImageCycleMap F r b m x))
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  exact exactCoefficientCycleLinearMap_naturality F r v m x.val

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
