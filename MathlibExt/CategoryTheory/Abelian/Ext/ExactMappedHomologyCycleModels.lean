/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactMappedHomologyKernelImageCokernel
public import MathlibExt.CategoryTheory.Abelian.Ext.MappedCoefficientHomologyImage

/-!
# Actual exact transport of original homology cycle models

The earned exact cycle map preserves killed-cycle preimages by original target
boundary transport and the actual complex-map square. It preserves original
target cycle-image spans and relative image boundaries before quotienting.
Native quotient maps therefore transport the published kernel/image/cokernel
cycle models and commute with their actual linear homology charts.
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

/-- **The actual exact source cycle map preserves original killed-cycle membership.**
For original `F,b,r,m`, a source cycle whose `Z(b)` image is an actual target boundary
maps to the killed-cycle preimage of the original exact target complex map `F(b)`.

Source: earned exact cycle naturality and original target-boundary containment.
-/
def exactMappedKilledCycleMap : coefficientKilledCycles r b m →ₗ[A]
    coefficientKilledCycles (r.map F) ((exactCoefficientFunctor F).mapShortComplex.map b) m :=
  LinearMap.codRestrict _
    ((exactCoefficientCycleLinearMap F r S m).comp (coefficientKilledCycles r b m).subtype)
    (fun z => by
      change (coefficientCycleMap (r.map F) ((exactCoefficientFunctor F).mapShortComplex.map b)
          m).hom (exactCoefficientCycleLinearMap F r S m z.val) ∈
        coefficientBoundaries (r.map F) (T.map (exactCoefficientFunctor F)) m
      rw [← exactCoefficientCycleLinearMap_naturality]
      exact exactCoefficientCycleLinearMap_boundary F r T m _ z.property)

/-- **Actual exact killed-cycle transport preserves original relative source boundaries.**
For original `F,b,r,m`, the source relative boundary predicate is carried into the
exact target relative boundary predicate by the original first-map exact image.

Source: earned original exact cycle-boundary transport before relative quotient mapping.
-/
theorem exactMappedKilledCycleMap_boundary
    (z : coefficientKilledCycles r b m) (hz : z ∈ coefficientKilledBoundaries r b m) :
    exactMappedKilledCycleMap F r b m z ∈ coefficientKilledBoundaries (r.map F)
      ((exactCoefficientFunctor F).mapShortComplex.map b) m := by
  change exactCoefficientCycleLinearMap F r S m z.val ∈
    coefficientBoundaries (r.map F) (S.map (exactCoefficientFunctor F)) m
  exact exactCoefficientCycleLinearMap_boundary F r S m z.val hz

/-- **The actual exact killed-cycle map descends to the original kernel cycle quotient.**
For original `F,b,r,m`, the source and target relative kernel models are mapped by
native `Submodule.mapQ` on the earned exact cycle map, across independent Ext worlds.

Source: actual relative boundary containment and native original quotient mapping.
-/
def exactMappedKernelModelMap :
    (coefficientKilledCycles r b m ⧸ coefficientKilledBoundaries r b m) →ₗ[A]
    (coefficientKilledCycles (r.map F) ((exactCoefficientFunctor F).mapShortComplex.map b) m ⧸
      coefficientKilledBoundaries (r.map F)
        ((exactCoefficientFunctor F).mapShortComplex.map b) m) :=
  (coefficientKilledBoundaries r b m).mapQ _ (exactMappedKilledCycleMap F r b m)
    (fun z hz => exactMappedKilledCycleMap_boundary F r b m z hz)

/-- **The actual exact kernel-model map commutes with its native linear homology kernel chart.**
For original `F,b,r,m`, the exact kernel cycle-quotient image reads the actual raw
homology-kernel map of the original source kernel vector.

Source: earned original kernel quotient representatives and exact homology class formula.
-/
theorem exactMappedKernelModelMap_naturality
    (z : coefficientKilledCycles r b m ⧸ coefficientKilledBoundaries r b m) :
    coefficientHomologyKernelEquiv (r.map F) ((exactCoefficientFunctor F).mapShortComplex.map b) m
        (exactMappedKernelModelMap F r b m z) =
      exactMappedHomologyKernelMap F r b m (coefficientHomologyKernelEquiv r b m z) := by
  refine Quotient.inductionOn' z ?_
  intro x
  change coefficientHomologyKernelEquiv (r.map F)
      ((exactCoefficientFunctor F).mapShortComplex.map b) m
      (Submodule.Quotient.mk (exactMappedKilledCycleMap F r b m x)) = _
  rw [coefficientHomologyKernelEquiv_mk, coefficientHomologyKernelEquiv_mk]
  apply Subtype.ext
  change (coefficientCycleClass (r.map F) (S.map (exactCoefficientFunctor F)) m).hom
      (exactCoefficientCycleLinearMap F r S m x.val) =
    exactCoefficientHomologyLinearMap F r S m ((coefficientCycleClass r S m).hom x.val)
  exact (exactCoefficientHomologyLinearMap_class F r S m x.val).symm

/-- **The actual exact target cycle map preserves the original target boundary/image span.**
For original `F,b,r,m`, exact target-cycle transport maps `B(T)+range Z(b)` into
the corresponding span of the exact target complex map, with explicit image witnesses.

Source: earned exact cycle-boundary containment and original exact cycle naturality.
-/
theorem exactMappedCokernelSpan : coefficientCokernelSpan r b m ≤
    (coefficientCokernelSpan (r.map F) ((exactCoefficientFunctor F).mapShortComplex.map b) m).comap
      (exactCoefficientCycleLinearMap F r T m) := by
  apply sup_le
  · intro z hz
    exact le_sup_left (exactCoefficientCycleLinearMap_boundary F r T m z hz)
  · rintro z ⟨x, rfl⟩
    change exactCoefficientCycleLinearMap F r T m ((coefficientCycleMap r b m).hom x) ∈ _
    rw [exactCoefficientCycleLinearMap_naturality]
    exact le_sup_right ⟨exactCoefficientCycleLinearMap F r S m x, rfl⟩

/-- **The actual exact target-cycle map descends to the original cokernel cycle quotient.**
For original `F,b,r,m`, the target-cycle cokernel models are mapped through the
earned span containment, with independent source and target Ext carriers.

Source: actual original target-span transport and native `Submodule.mapQ`.
-/
def exactMappedCokernelModelMap :
    (coefficientCycles r T m ⧸ coefficientCokernelSpan r b m) →ₗ[A]
    (coefficientCycles (r.map F) (T.map (exactCoefficientFunctor F)) m ⧸
      coefficientCokernelSpan (r.map F) ((exactCoefficientFunctor F).mapShortComplex.map b) m) :=
  (coefficientCokernelSpan r b m).mapQ _ (exactCoefficientCycleLinearMap F r T m)
    (exactMappedCokernelSpan F r b m)

/-- **The actual exact cokernel-model map commutes with the original native cokernel chart.**
For original `F,b,r,m`, the exact target-cycle quotient reads the actual raw
native categorical cokernel image of its original source quotient vector.

Source: native cokernel projection square and earned exact homology class formula.
-/
theorem exactMappedCokernelModelMap_naturality
    (z : coefficientCycles r T m ⧸ coefficientCokernelSpan r b m) :
    coefficientHomologyCokernelEquiv (r.map F) ((exactCoefficientFunctor F).mapShortComplex.map b) m
        (exactMappedCokernelModelMap F r b m z) =
      exactMappedHomologyCokernelMap F r b m (coefficientHomologyCokernelEquiv r b m z) := by
  refine Quotient.inductionOn' z ?_
  intro x
  change coefficientHomologyCokernelEquiv (r.map F)
      ((exactCoefficientFunctor F).mapShortComplex.map b) m
      (Submodule.Quotient.mk (exactCoefficientCycleLinearMap F r T m x)) = _
  rw [coefficientHomologyCokernelEquiv_mk, coefficientHomologyCokernelEquiv_mk,
    exactMappedHomologyCokernelMap_projection, exactCoefficientHomologyLinearMap_class]

/-- **The actual exact target cycle map preserves original cycle-image membership.**
For original `F,b,r,m`, an original target cycle image maps to an exact target
cycle image by the actual original source-cycle witness.

Source: the earned original exact cycle naturality square.
-/
def exactMappedImageCycleMap : coefficientImageCycles r b m →ₗ[A]
    coefficientImageCycles (r.map F) ((exactCoefficientFunctor F).mapShortComplex.map b) m :=
  LinearMap.codRestrict _
    ((exactCoefficientCycleLinearMap F r T m).comp (coefficientImageCycles r b m).subtype)
    (fun z => by
      obtain ⟨x, rfl⟩ := z.property
      exact ⟨exactCoefficientCycleLinearMap F r S m x,
        (exactCoefficientCycleLinearMap_naturality F r b m x).symm⟩)

/-- **The actual exact cycle-image map preserves original relative target boundaries.**
For original `F,b,r,m`, every actual relative target boundary of the image-cycle
model maps to the corresponding relative target boundary in the exact target model.

Source: earned original exact target-cycle boundary transport.
-/
theorem exactMappedImageCycleMap_boundary
    (z : coefficientImageCycles r b m) (hz : z ∈ coefficientImageBoundaries r b m) :
    exactMappedImageCycleMap F r b m z ∈ coefficientImageBoundaries (r.map F)
      ((exactCoefficientFunctor F).mapShortComplex.map b) m := by
  change exactCoefficientCycleLinearMap F r T m z.val ∈
    coefficientBoundaries (r.map F) (T.map (exactCoefficientFunctor F)) m
  exact exactCoefficientCycleLinearMap_boundary F r T m z.val hz

/-- **The actual exact cycle-image map descends to the original homology-image quotient.**
For original `F,b,r,m`, the cycle-image relative quotients are mapped by native
quotient mapping on the earned exact image-cycle map.

Source: actual original relative image boundary containment and `Submodule.mapQ`.
-/
def exactMappedImageModelMap :
    (coefficientImageCycles r b m ⧸ coefficientImageBoundaries r b m) →ₗ[A]
    (coefficientImageCycles (r.map F) ((exactCoefficientFunctor F).mapShortComplex.map b) m ⧸
      coefficientImageBoundaries (r.map F) ((exactCoefficientFunctor F).mapShortComplex.map b) m) :=
  (coefficientImageBoundaries r b m).mapQ _ (exactMappedImageCycleMap F r b m)
    (fun z hz => exactMappedImageCycleMap_boundary F r b m z hz)

/-- **The actual exact image-model map commutes with its native linear homology image chart.**
For original `F,b,r,m`, the exact cycle-image quotient reads the actual native
image-map transport of its source image vector.

Source: original image quotient representatives and earned exact homology class formula.
-/
theorem exactMappedImageModelMap_naturality
    (z : coefficientImageCycles r b m ⧸ coefficientImageBoundaries r b m) :
    coefficientHomologyImageEquiv (r.map F) ((exactCoefficientFunctor F).mapShortComplex.map b) m
        (exactMappedImageModelMap F r b m z) =
      exactMappedHomologyImageMap F r b m (coefficientHomologyImageEquiv r b m z) := by
  refine Quotient.inductionOn' z ?_
  intro x
  change coefficientHomologyImageEquiv (r.map F)
      ((exactCoefficientFunctor F).mapShortComplex.map b) m
      (Submodule.Quotient.mk (exactMappedImageCycleMap F r b m x)) = _
  rw [coefficientHomologyImageEquiv_mk, coefficientHomologyImageEquiv_mk]
  apply Subtype.ext
  exact (exactCoefficientHomologyLinearMap_class F r T m x.val).symm

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
