/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.JointExactHomologyCokernelChart

/-!
# Original-complex naturality of actual joint exact homology models

Original complex maps act on the two actual target homology and cycle modules.
Exact comparison naturality gives the joint source squares. Original boundary
containment is proved componentwise before the killed-cycle and target-span
quotient maps. The earned native kernel and cokernel charts retain those actual
original maps, not an expected family comparison.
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

/-- **Original complex maps act on the two actual exact target homology modules.**
For original `F,G,b,r,m`, the map is the product of the actual target homology
maps of `F(b)` and `G(b)`, with the two independent target carriers.

Source: native original exact target homology maps and linear product-map construction.
-/
def jointExactHomologyTargetMap :
    ((coefficientHomologyFunctor (r.map F) m).obj (S.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (S.map (exactCoefficientFunctor G))) →ₗ[A]
    ((coefficientHomologyFunctor (r.map F) m).obj (T.map (exactCoefficientFunctor F)) ×
      (coefficientHomologyFunctor (r.map G) m).obj (T.map (exactCoefficientFunctor G))) :=
  ((coefficientHomologyFunctor (r.map F) m).map
      ((exactCoefficientFunctor F).mapShortComplex.map b)).hom.prodMap
    ((coefficientHomologyFunctor (r.map G) m).map
      ((exactCoefficientFunctor G).mapShortComplex.map b)).hom

/-- **Original complex maps act on the two actual target cycle modules.**
For original `F,G,b,r,m`, the map is the product of the original concrete cycle
maps of `F(b)` and `G(b)`.

Source: actual original target cycle maps and native linear product map.
-/
def jointExactHomologyTargetCycleMap :
    (coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m ×
      coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m) →ₗ[A]
    (coefficientCycles (r.map F) (T.map (exactCoefficientFunctor F)) m ×
      coefficientCycles (r.map G) (T.map (exactCoefficientFunctor G)) m) :=
  (coefficientCycleMap (r.map F) ((exactCoefficientFunctor F).mapShortComplex.map b) m).hom.prodMap
    (coefficientCycleMap (r.map G) ((exactCoefficientFunctor G).mapShortComplex.map b) m).hom

/-- **Actual original joint homology comparisons are natural for original complex maps.**
For original `F,G,b,r,m,h`, the joint map after `H_C(b)` equals the two actual
target homology maps after the original joint comparison.

Source: the two earned original raw exact homology naturality squares.
-/
theorem jointExactHomologyLinearMap_naturality
    (h : (coefficientHomologyFunctor r m).obj S) :
    jointExactHomologyLinearMap F G r T m (((coefficientHomologyFunctor r m).map b).hom h) =
      jointExactHomologyTargetMap F G r b m (jointExactHomologyLinearMap F G r S m h) := by
  apply Prod.ext
  · exact exactCoefficientHomologyLinearMap_naturality F r S m b h
  · exact exactCoefficientHomologyLinearMap_naturality G r S m b h

/-- **Actual original joint cycle maps are natural for original complex maps.**
For original `F,G,b,r,m,z`, the joint cycle image after the original source cycle
map is the actual target product cycle map of the original joint cycle image.

Source: the two earned original exact cycle naturality squares.
-/
theorem jointExactHomologyCycleMap_naturality (z : coefficientCycles r S m) :
    jointExactHomologyCycleMap F G r T m ((coefficientCycleMap r b m).hom z) =
      jointExactHomologyTargetCycleMap F G r b m (jointExactHomologyCycleMap F G r S m z) := by
  apply Prod.ext
  · exact exactCoefficientCycleLinearMap_naturality F r b m z
  · exact exactCoefficientCycleLinearMap_naturality G r b m z

/-- **The actual target product class map commutes with original complex maps.**
For original `F,G,b,r,m`, target cycle pairs retain their actual target native
homology maps under the original two cycle-class naturality squares.

Source: native actual target cycle-class naturality, componentwise.
-/
theorem jointExactHomologyTargetClassMap_naturality
    (p : coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m ×
      coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m) :
    jointExactHomologyTargetMap F G r b m (jointExactHomologyTargetClassMap F G r S m p) =
      jointExactHomologyTargetClassMap F G r T m
        (jointExactHomologyTargetCycleMap F G r b m p) := by
  apply Prod.ext
  · exact congrArg (fun f : ModuleCat.of A
        (coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m) ⟶
      (coefficientHomologyFunctor (r.map F) m).obj (T.map (exactCoefficientFunctor F)) => f.hom p.1)
      (coefficientCycleClass_naturality (r.map F)
        ((exactCoefficientFunctor F).mapShortComplex.map b) m)
  · exact congrArg (fun f : ModuleCat.of A
        (coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m) ⟶
      (coefficientHomologyFunctor (r.map G) m).obj (T.map (exactCoefficientFunctor G)) => f.hom p.2)
      (coefficientCycleClass_naturality (r.map G)
        ((exactCoefficientFunctor G).mapShortComplex.map b) m)

/-- **Original target cycle maps preserve the actual joint product boundary module.**
For original `F,G,b,r,m`, each target component preserves its original boundary
module, so the product target cycle map preserves the actual product boundary predicate.

Source: original complex-map boundary transport in the two actual exact target worlds.
-/
theorem jointExactHomologyTargetCycleMap_boundaries
    (p : coefficientCycles (r.map F) (S.map (exactCoefficientFunctor F)) m ×
      coefficientCycles (r.map G) (S.map (exactCoefficientFunctor G)) m)
    (hp : p ∈ jointExactHomologyTargetBoundaries F G r S m) :
    jointExactHomologyTargetCycleMap F G r b m p ∈ jointExactHomologyTargetBoundaries F G r T m :=
  ⟨coefficientCycleMap_boundaries (r.map F) ((exactCoefficientFunctor F).mapShortComplex.map b)
      m p.1 hp.1,
    coefficientCycleMap_boundaries (r.map G) ((exactCoefficientFunctor G).mapShortComplex.map b)
      m p.2 hp.2⟩

/-- **Original complex maps transport the actual jointly killed-cycle preimage.**
For original `F,G,b,r,m`, the source cycle map sends a jointly killed cycle to a
jointly killed cycle, using exact naturality and original product-boundary containment.

Source: earned joint cycle naturality and actual target product-boundary preservation.
-/
def jointExactHomologyKilledCycleMap :
    jointExactHomologyKilledCycles F G r S m →ₗ[A] jointExactHomologyKilledCycles F G r T m :=
  LinearMap.codRestrict _
    ((coefficientCycleMap r b m).hom.comp (jointExactHomologyKilledCycles F G r S m).subtype)
    (fun z => by
      change jointExactHomologyCycleMap F G r T m ((coefficientCycleMap r b m).hom z.val) ∈ _
      rw [jointExactHomologyCycleMap_naturality]
      exact jointExactHomologyTargetCycleMap_boundaries F G r b m _ z.property)

/-- **The original jointly killed-cycle map preserves actual relative source boundaries.**
For original `F,G,b,r,m`, its source boundary predicate is transported by the
actual original source complex cycle map, before quotienting.

Source: native original source cycle-boundary containment.
-/
theorem jointExactHomologyKilledCycleMap_boundaries
    (z : jointExactHomologyKilledCycles F G r S m)
    (hz : z ∈ jointExactHomologyKilledBoundaries F G r S m) :
    jointExactHomologyKilledCycleMap F G r b m z ∈
      jointExactHomologyKilledBoundaries F G r T m := by
  change (coefficientCycleMap r b m).hom z.val ∈ coefficientBoundaries r T m
  exact coefficientCycleMap_boundaries r b m z.val hz

/-- **Original complex maps induce actual relative joint-kernel quotient maps.**
For original `F,G,b,r,m`, the map of the two jointly killed-cycle quotients is
native quotient mapping on the actual source cycle map with proved relative boundaries.

Source: earned jointly killed-cycle containment and native `Submodule.mapQ`.
-/
def jointExactHomologyKernelModelMap :
    (jointExactHomologyKilledCycles F G r S m ⧸ jointExactHomologyKilledBoundaries F G r S m) →ₗ[A]
    (jointExactHomologyKilledCycles F G r T m ⧸ jointExactHomologyKilledBoundaries F G r T m) :=
  (jointExactHomologyKilledBoundaries F G r S m).mapQ _
    (jointExactHomologyKilledCycleMap F G r b m)
    (fun z hz => jointExactHomologyKilledCycleMap_boundaries F G r b m z hz)

/-- **The actual joint kernel-model map commutes with the original source native homology map.**
For original `F,G,b,r,m,z`, its target kernel-chart vector is `H_C(b)` of its
source kernel-chart vector, with original cycle representatives retained.

Source: actual joint kernel quotient representatives and original source cycle-class naturality.
-/
theorem jointExactHomologyKernelModelMap_naturality
    (z : jointExactHomologyKilledCycles F G r S m ⧸ jointExactHomologyKilledBoundaries F G r S m) :
    (jointExactHomologyKernelEquiv F G r T m (jointExactHomologyKernelModelMap F G r b m z)).val =
      ((coefficientHomologyFunctor r m).map b).hom
        (jointExactHomologyKernelEquiv F G r S m z).val := by
  refine Quotient.inductionOn' z ?_
  intro x
  change (jointExactHomologyKernelEquiv F G r T m (Submodule.Quotient.mk
      (jointExactHomologyKilledCycleMap F G r b m x))).val = _
  rw [jointExactHomologyKernelEquiv_mk, jointExactHomologyKernelEquiv_mk]
  change (coefficientCycleClass r T m).hom ((coefficientCycleMap r b m).hom x.val) =
    ((coefficientHomologyFunctor r m).map b).hom ((coefficientCycleClass r S m).hom x.val)
  exact (congrArg (fun f : ModuleCat.of A (coefficientCycles r S m) ⟶
    (coefficientHomologyFunctor r m).obj T => f.hom x.val)
    (coefficientCycleClass_naturality r b m)).symm

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
