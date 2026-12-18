/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactMappedHomologyCycleCriteria
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Actual exact transport of original homology-map kernels, images and cokernels

The earned raw exact homology square maps the full native linear kernel and
image of every original homology map. Its actual image-containment proof gives
the native cokernel quotient map, then the native categorical cokernel charts.
No kernel/cokernel comparison or preservation outcome is a construction hypothesis.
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
  {X Y : C} (r : Retract X Y)
  {S T : ShortComplex (CoefficientObstructionDiagram C A)} (b : S ⟶ T) (m : ℕ)

/-- **The actual exact homology square maps the original full linear homology kernel.**
For original `F,b,r,m`, the map `ker H_C(b)→ker H_D(Fb)` is the actual source
homology comparison corestricted using the earned original exact homology square.

Source: native linear kernel and actual raw exact homology naturality.
-/
def exactMappedHomologyKernelMap : (((coefficientHomologyFunctor r m).map b).hom).ker →ₗ[A]
    (((coefficientHomologyFunctor (r.map F) m).map
      ((exactCoefficientFunctor F).mapShortComplex.map b)).hom).ker :=
  LinearMap.codRestrict _
    ((exactCoefficientHomologyLinearMap F r S m).comp
      (((coefficientHomologyFunctor r m).map b).hom).ker.subtype)
    (fun z => by
      change ((coefficientHomologyFunctor (r.map F) m).map
          ((exactCoefficientFunctor F).mapShortComplex.map b)).hom
        (exactCoefficientHomologyLinearMap F r S m z.val) = 0
      rw [← exactCoefficientHomologyLinearMap_naturality, z.property, map_zero])

/-- **The actual exact kernel map retains the original source homology vector.**
For original `F,b,r,m` and kernel vector `z`, its target vector is the actual
raw source homology comparison of `z.val`.

Source: native corestriction of the earned exact homology map.
-/
theorem exactMappedHomologyKernelMap_val
    (z : (((coefficientHomologyFunctor r m).map b).hom).ker) :
    (exactMappedHomologyKernelMap F r b m z).val =
      exactCoefficientHomologyLinearMap F r S m z.val := rfl

/-- **The actual exact target homology map preserves the original homology-image range.**
For original `F,b,r,m`, every original image vector has an actual source preimage;
its exact target image has the exact source-comparison vector as an image witness.

Source: the earned original raw homology square, before any quotient mapping.
-/
theorem exactMappedHomology_range
    (z : (coefficientHomologyFunctor r m).obj T)
    (hz : z ∈ ((coefficientHomologyFunctor r m).map b).hom.range) :
    exactCoefficientHomologyLinearMap F r T m z ∈
      ((coefficientHomologyFunctor (r.map F) m).map
        ((exactCoefficientFunctor F).mapShortComplex.map b)).hom.range := by
  obtain ⟨x, rfl⟩ := hz
  exact ⟨exactCoefficientHomologyLinearMap F r S m x,
    (exactCoefficientHomologyLinearMap_naturality F r S m b x).symm⟩

/-- **The actual exact homology square maps the original full linear homology image.**
For original `F,b,r,m`, the map `range H_C(b)→range H_D(Fb)` is the actual target
homology comparison, corestricted by the earned original image witness.

Source: native range corestriction and actual homology-image transport.
-/
def exactMappedHomologyImageMap : ((coefficientHomologyFunctor r m).map b).hom.range →ₗ[A]
    ((coefficientHomologyFunctor (r.map F) m).map
      ((exactCoefficientFunctor F).mapShortComplex.map b)).hom.range :=
  LinearMap.codRestrict _
    ((exactCoefficientHomologyLinearMap F r T m).comp
      ((coefficientHomologyFunctor r m).map b).hom.range.subtype)
    (fun z => exactMappedHomology_range F r b m z.val z.property)

/-- **The actual exact target comparison induces the original homology-image quotient map.**
For original `F,b,r,m`, the native quotient of target homology by `range H_C(b)`
maps to the corresponding exact target quotient, using the proved image containment.

Source: actual original target comparison and native `Submodule.mapQ`.
-/
def exactMappedHomologyCokernelQuotientMap :
    ((coefficientHomologyFunctor r m).obj T ⧸
      ((coefficientHomologyFunctor r m).map b).hom.range) →ₗ[A]
    ((coefficientHomologyFunctor (r.map F) m).obj (T.map (exactCoefficientFunctor F)) ⧸
      ((coefficientHomologyFunctor (r.map F) m).map
        ((exactCoefficientFunctor F).mapShortComplex.map b)).hom.range) :=
  ((coefficientHomologyFunctor r m).map b).hom.range.mapQ _
    (exactCoefficientHomologyLinearMap F r T m)
    (fun z hz => exactMappedHomology_range F r b m z hz)

/-- **The exact homology-image quotient map retains the original target class representative.**
For original `F,b,r,m,z`, `[z]` maps to the native quotient class of `F_H(z)`.

Source: the actual native quotient-map representative equation.
-/
theorem exactMappedHomologyCokernelQuotientMap_mk
    (z : (coefficientHomologyFunctor r m).obj T) :
    exactMappedHomologyCokernelQuotientMap F r b m (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (exactCoefficientHomologyLinearMap F r T m z) := rfl

/-- **The actual exact homology square maps the original native categorical cokernel carrier.**
For original `F,b,r,m`, the raw linear cokernel map uses the native original
cokernel/range-quotient chart, the earned quotient map, and the inverse target chart.

Source: native module cokernel charts and actual original homology-image quotient transport.
-/
def exactMappedHomologyCokernelMap : cokernel ((coefficientHomologyFunctor r m).map b) →ₗ[A]
    cokernel ((coefficientHomologyFunctor (r.map F) m).map
      ((exactCoefficientFunctor F).mapShortComplex.map b)) :=
  (ModuleCat.cokernelIsoRangeQuotient ((coefficientHomologyFunctor (r.map F) m).map
      ((exactCoefficientFunctor F).mapShortComplex.map b))).inv.hom.comp
    ((exactMappedHomologyCokernelQuotientMap F r b m).comp
      (ModuleCat.cokernelIsoRangeQuotient ((coefficientHomologyFunctor r m).map b)).hom.hom)

/-- **The actual exact cokernel map keeps the original native cokernel projection square.**
For original `F,b,r,m,z`, the image of `π_C(z)` is `π_D(F_H(z))`, with both
native categorical cokernel charts earned from the actual homology maps.

Source: native cokernel quotient representatives and actual exact target comparison.
-/
theorem exactMappedHomologyCokernelMap_projection
    (z : (coefficientHomologyFunctor r m).obj T) :
    exactMappedHomologyCokernelMap F r b m
        ((cokernel.π ((coefficientHomologyFunctor r m).map b)).hom z) =
      (cokernel.π ((coefficientHomologyFunctor (r.map F) m).map
        ((exactCoefficientFunctor F).mapShortComplex.map b))).hom
        (exactCoefficientHomologyLinearMap F r T m z) := by
  have hc := congrArg (fun f : (coefficientHomologyFunctor r m).obj T ⟶ ModuleCat.of A
      ((coefficientHomologyFunctor r m).obj T ⧸
        ((coefficientHomologyFunctor r m).map b).hom.range) => f.hom z)
    (ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom
      ((coefficientHomologyFunctor r m).map b))
  change (ModuleCat.cokernelIsoRangeQuotient ((coefficientHomologyFunctor (r.map F) m).map
      ((exactCoefficientFunctor F).mapShortComplex.map b))).inv.hom
      (exactMappedHomologyCokernelQuotientMap F r b m
        ((ModuleCat.cokernelIsoRangeQuotient ((coefficientHomologyFunctor r m).map b)).hom.hom
          ((cokernel.π ((coefficientHomologyFunctor r m).map b)).hom z))) = _
  rw [hc, exactMappedHomologyCokernelQuotientMap_mk]
  exact congrArg (fun f : ModuleCat.of A
      ((coefficientHomologyFunctor (r.map F) m).obj (T.map (exactCoefficientFunctor F)) ⧸
        ((coefficientHomologyFunctor (r.map F) m).map
          ((exactCoefficientFunctor F).mapShortComplex.map b)).hom.range) ⟶
      cokernel ((coefficientHomologyFunctor (r.map F) m).map
        ((exactCoefficientFunctor F).mapShortComplex.map b)) =>
      f.hom (exactCoefficientHomologyLinearMap F r T m z))
    (ModuleCat.range_mkQ_cokernelIsoRangeQuotient_inv
      ((coefficientHomologyFunctor (r.map F) m).map
        ((exactCoefficientFunctor F).mapShortComplex.map b)))

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
