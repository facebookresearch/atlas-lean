/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.MappedCoefficientHomologyImage

/-!
# Actual original-square image quotient functor and homology factorization

The original target cycle map transports actual cycle images by the source
square. Relative target-boundary containment is earned before quotient mapping.
The actual native image chart is natural on original homology vectors, and its
model gives the original homology-map factorization, without an input image object.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram

universe u v w uA

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {A : Type uA} [Ring A] {X Y : C} (r : Retract X Y) (m : ℕ)
  {S T S' T' : ShortComplex (CoefficientObstructionDiagram C A)}
  (b : S ⟶ T) (b' : S' ⟶ T') (u : S ⟶ S') (v : T ⟶ T') (h : b ≫ v = u ≫ b')

/-- **An original complex square transports actual cycle images by its target map.**
For original `b,b',u,v,r,m`, `Z(v)` maps `range Z(b)` into `range Z(b')`, with
the actual source-cycle map providing the original target-image witness.

Source: the earned original cycle-map square on actual image representatives.
-/
def coefficientImageCycleSquareMap :
    coefficientImageCycles r b m →ₗ[A] coefficientImageCycles r b' m :=
  LinearMap.codRestrict _
    ((coefficientCycleMap r v m).hom.comp (coefficientImageCycles r b m).subtype)
    (fun z => by
      obtain ⟨x, hx⟩ := z.property
      refine ⟨(coefficientCycleMap r u m).hom x, ?_⟩
      have hs := congrArg (fun f : ModuleCat.of A (coefficientCycles r S m) ⟶
        ModuleCat.of A (coefficientCycles r T' m) => f.hom x)
        (coefficientCycleMap_square r m b b' u v h)
      exact hs.symm.trans (congrArg (coefficientCycleMap r v m).hom hx))

/-- **The actual image-cycle square map preserves original relative target boundaries.**
For original square data and `z∈B_1(b)`, the actual image-cycle map lands in `B_1(b')`
by original target boundary transport under `v`.

Source: actual target-cycle boundary containment before the relative image quotient.
-/
theorem coefficientImageCycleSquareMap_boundary
    (z : coefficientImageCycles r b m) (hz : z ∈ coefficientImageBoundaries r b m) :
    coefficientImageCycleSquareMap r m b b' u v h z ∈ coefficientImageBoundaries r b' m := by
  change (coefficientCycleMap r v m).hom z.val ∈ coefficientBoundaries r T' m
  exact coefficientCycleMap_boundaries r v m z.val hz

/-- **The original square descends to the actual image-cycle relative quotient.**
For original square data, `Z_1(b)/B_1(b)→Z_1(b')/B_1(b')` is native quotient mapping
of the actual target image-cycle map, with proved relative boundary containment.

Source: actual image-cycle map and native `Submodule.mapQ`.
-/
def coefficientImageQuotientSquareMap :
    (coefficientImageCycles r b m ⧸ coefficientImageBoundaries r b m) →ₗ[A]
      (coefficientImageCycles r b' m ⧸ coefficientImageBoundaries r b' m) :=
  (coefficientImageBoundaries r b m).mapQ (coefficientImageBoundaries r b' m)
    (coefficientImageCycleSquareMap r m b b' u v h)
    (fun z hz => coefficientImageCycleSquareMap_boundary r m b b' u v h z hz)

/-- **The actual image quotient map commutes with the original native target homology map.**
For original square data and quotient vector `z`, its target image-chart vector
is the actual `H(v)` image of its source image-chart vector.

Source: earned original image quotient representatives and target cycle-class naturality.
-/
theorem coefficientImageQuotientSquareMap_naturality
    (z : coefficientImageCycles r b m ⧸ coefficientImageBoundaries r b m) :
    (coefficientHomologyImageEquiv r b' m
        (coefficientImageQuotientSquareMap r m b b' u v h z)).val =
      ((coefficientHomologyFunctor r m).map v).hom
        (coefficientHomologyImageEquiv r b m z).val := by
  refine Quotient.inductionOn' z ?_
  intro x
  change (coefficientHomologyImageEquiv r b' m (Submodule.Quotient.mk
      (coefficientImageCycleSquareMap r m b b' u v h x))).val = _
  rw [coefficientHomologyImageEquiv_mk, coefficientHomologyImageEquiv_mk]
  change (coefficientCycleClass r T' m).hom ((coefficientCycleMap r v m).hom x.val) =
    ((coefficientHomologyFunctor r m).map v).hom ((coefficientCycleClass r T m).hom x.val)
  exact (congrArg (fun f : ModuleCat.of A (coefficientCycles r T m) ⟶
    (coefficientHomologyFunctor r m).obj T' => f.hom x.val)
    (coefficientCycleClass_naturality r v m)).symm

/-- **Actual image-cycle relative quotients form a functor on original coefficient complex arrows.**
For original arrow `a`, the object is `Z_1(a)/B_1(a)`, with maps given by the earned
original target-cycle image quotient maps.

Source: actual image square maps and original cycle-map identity/composition.
-/
def coefficientImageModelFunctor :
    Arrow (ShortComplex (CoefficientObstructionDiagram C A)) ⥤ ModuleCat.{w} A where
  obj a := ModuleCat.of A (coefficientImageCycles r a.hom m ⧸ coefficientImageBoundaries r a.hom m)
  map {a b} f := ModuleCat.ofHom
    (coefficientImageQuotientSquareMap r m a.hom b.hom f.left f.right f.w.symm)
  map_id a := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    refine Quotient.inductionOn' z ?_
    intro x
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    change (coefficientCycleMap r (𝟙 a.right) m).hom x.val = x.val
    rw [coefficientCycleMap_id] <;> rfl
  map_comp f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    refine Quotient.inductionOn' z ?_
    intro x
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    change (coefficientCycleMap r (f.right ≫ g.right) m).hom x.val =
      (coefficientCycleMap r g.right m).hom ((coefficientCycleMap r f.right m).hom x.val)
    rw [coefficientCycleMap_comp] <;> rfl

/-- **The actual image model receives the original native homology map through its linear image.**
For original arrow `a`, the factor map sends a source homology vector to its actual
native `H(a)` image, then the inverse earned image-cycle quotient chart.

Source: native linear-map range corestriction and the earned original image equivalence.
-/
def coefficientImageModelFactor
    (a : Arrow (ShortComplex (CoefficientObstructionDiagram C A))) :
    (coefficientHomologyFunctor r m).obj a.left ⟶ (coefficientImageModelFunctor r m).obj a :=
  ModuleCat.ofHom ((coefficientHomologyImageEquiv r a.hom m).symm.toLinearMap.comp
    (LinearMap.codRestrict _ ((coefficientHomologyFunctor r m).map a.hom).hom
      (fun x => ⟨x, rfl⟩)))

/-- **The actual image model includes in the original target native homology module.**
For original arrow `a`, its inclusion is the earned native image equivalence
followed by the actual linear range subtype.

Source: the actual image-cycle quotient chart and native homology-map range inclusion.
-/
def coefficientImageModelInclusion
    (a : Arrow (ShortComplex (CoefficientObstructionDiagram C A))) :
    (coefficientImageModelFunctor r m).obj a ⟶ (coefficientHomologyFunctor r m).obj a.right :=
  ModuleCat.ofHom (((coefficientHomologyFunctor r m).map a.hom).hom.range.subtype.comp
    (coefficientHomologyImageEquiv r a.hom m).toLinearMap)

/-- **The original native homology arrow factors through its actual image-cycle model.**
For original arrow `a`, the factor map followed by the actual image inclusion
equals `H(a)`. The image model is earned from original cycle classes, not supplied.

Source: native range corestriction and the inverse identities of the actual image equivalence.
-/
theorem coefficientImageModel_factorization
    (a : Arrow (ShortComplex (CoefficientObstructionDiagram C A))) :
    coefficientImageModelFactor r m a ≫ coefficientImageModelInclusion r m a =
      (coefficientHomologyFunctor r m).map a.hom := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (coefficientHomologyImageEquiv r a.hom m
      ((coefficientHomologyImageEquiv r a.hom m).symm
        ⟨((coefficientHomologyFunctor r m).map a.hom).hom x, ⟨x, rfl⟩⟩)).val = _
  rw [LinearEquiv.apply_symm_apply] <;> rfl

end CategoryTheory.Abelian.Ext.CoefficientObstructionDiagram
