/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.MappedCoefficientCokernelNaturality
public import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Actual original-arrow functors of homology kernel and cokernel presentations

Objects are the proved original cycle subquotients. Original arrow squares map
them by the earned cycle/boundary quotient maps. Identity and composition retain
the original concrete cycle maps. Their native kernel inclusions and cokernel
projections are natural; no generic source-kernel or cokernel sequence factory is rebuilt.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {A : Type uA} [Ring A] {X Y : C} (r : Retract X Y) (m : ℕ)

/-- **Actual homology-kernel cycle subquotients form a functor on original complex arrows.**
For original `a:S→T`, its module is `Z_0(a)/B_0(a)`. An original arrow square
maps it through the actual source-cycle quotient map, with native identity and composition.

Source: earned original killed-cycle square maps and concrete cycle-map functor laws.
-/
def coefficientKernelModelFunctor :
    Arrow (ShortComplex (CoefficientObstructionDiagram C A)) ⥤ ModuleCat.{w} A where
  obj a := ModuleCat.of A (coefficientKilledCycles r a.hom m ⧸
    coefficientKilledBoundaries r a.hom m)
  map {a b} f := ModuleCat.ofHom
    (coefficientKernelQuotientSquareMap r m a.hom b.hom f.left f.right f.w.symm)
  map_id a := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    refine Quotient.inductionOn' z ?_
    intro x
    rw [coefficientKernelQuotientSquareMap_mk]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    change (coefficientCycleMap r (𝟙 a.left) m).hom x.val = x.val
    rw [coefficientCycleMap_id] <;> rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    refine Quotient.inductionOn' z ?_
    intro x
    rw [coefficientKernelQuotientSquareMap_mk, coefficientKernelQuotientSquareMap_mk,
      coefficientKernelQuotientSquareMap_mk]
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    change (coefficientCycleMap r (f.left ≫ g.left) m).hom x.val =
      (coefficientCycleMap r g.left m).hom ((coefficientCycleMap r f.left m).hom x.val)
    rw [coefficientCycleMap_comp] <;> rfl

/-- **Actual homology-cokernel target-cycle quotients form a functor on original complex arrows.**
For original `a:S→T`, its module is `Z(T)/(B(T)+range Z(a))`. An original arrow
square maps it through the actual target-cycle quotient map.

Source: earned original target-span square maps and concrete cycle-map functor laws.
-/
def coefficientCokernelModelFunctor :
    Arrow (ShortComplex (CoefficientObstructionDiagram C A)) ⥤ ModuleCat.{w} A where
  obj a := ModuleCat.of A (coefficientCycles r a.right m ⧸ coefficientCokernelSpan r a.hom m)
  map {a b} f := ModuleCat.ofHom
    (coefficientCokernelQuotientSquareMap r m a.hom b.hom f.left f.right f.w.symm)
  map_id a := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    refine Quotient.inductionOn' z ?_
    intro x
    rw [coefficientCokernelQuotientSquareMap_mk]
    rw [coefficientCycleMap_id] <;> rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    refine Quotient.inductionOn' z ?_
    intro x
    rw [coefficientCokernelQuotientSquareMap_mk, coefficientCokernelQuotientSquareMap_mk,
      coefficientCokernelQuotientSquareMap_mk]
    rw [coefficientCycleMap_comp] <;> rfl

/-- **The earned actual kernel-model inclusions are natural into original source homology.**
For fixed `r,m`, each original arrow `a` maps its relative kernel quotient into
the actual source homology through the native kernel chart and inclusion.

Source: the proved categorical kernel-chart naturality and native kernel lift equation.
-/
def coefficientKernelModelInclusion :
    coefficientKernelModelFunctor r m ⟶ Arrow.leftFunc ⋙ coefficientHomologyFunctor r m where
  app a := (coefficientHomologyKernelIso r a.hom m).hom ≫
    kernel.ι ((coefficientHomologyFunctor r m).map a.hom)
  naturality {a b} f := by
    rw [← Category.assoc, coefficientHomologyKernelIso_naturality, Category.assoc]
    simp only [kernel.map, kernel.lift_ι, Category.assoc]

/-- **The earned actual cokernel-model projections are natural from original target homology.**
For fixed `r,m`, each original arrow `a` maps target homology to its actual target
cycle quotient through native cokernel projection and the inverse earned chart.

Source: proved categorical cokernel-chart naturality and native cokernel projection equations.
-/
def coefficientCokernelModelProjection :
    Arrow.rightFunc ⋙ coefficientHomologyFunctor r m ⟶ coefficientCokernelModelFunctor r m where
  app a := cokernel.π ((coefficientHomologyFunctor r m).map a.hom) ≫
    (coefficientHomologyCokernelIso r a.hom m).inv
  naturality {a b} f := by
    apply (cancel_mono (coefficientHomologyCokernelIso r b.hom m).hom).1
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [coefficientHomologyCokernelIso_naturality]
    simp [Category.assoc, cokernel.map]

/-- **The native kernel-model inclusion is killed by the actual original homology arrow.**
For every original complex arrow, its actual kernel relative-quotient inclusion
followed by `H(a)` is zero, naturally in the original arrow squares.

Source: the native homology-map kernel condition through the earned original kernel chart.
-/
theorem coefficientKernelModelInclusion_arrow_zero :
    coefficientKernelModelInclusion r m ≫
      Functor.whiskerRight Arrow.leftToRight (coefficientHomologyFunctor r m) = 0 := by
  apply NatTrans.ext
  funext a
  change ((coefficientHomologyKernelIso r a.hom m).hom ≫
    kernel.ι ((coefficientHomologyFunctor r m).map a.hom)) ≫
      (coefficientHomologyFunctor r m).map a.hom = 0
  rw [Category.assoc, kernel.condition, comp_zero]

/-- **The native cokernel-model projection kills the actual original homology arrow.**
For every original complex arrow, `H(a)` followed by the earned target cycle-quotient
projection is zero, naturally in the original arrow squares.

Source: the native homology-map cokernel condition and actual inverse quotient chart.
-/
theorem coefficientArrow_cokernelModelProjection_zero :
    Functor.whiskerRight Arrow.leftToRight (coefficientHomologyFunctor r m) ≫
      coefficientCokernelModelProjection r m = 0 := by
  apply NatTrans.ext
  funext a
  change (coefficientHomologyFunctor r m).map a.hom ≫
    (cokernel.π ((coefficientHomologyFunctor r m).map a.hom) ≫
      (coefficientHomologyCokernelIso r a.hom m).inv) = 0
  rw [← Category.assoc, cokernel.condition, zero_comp]

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
