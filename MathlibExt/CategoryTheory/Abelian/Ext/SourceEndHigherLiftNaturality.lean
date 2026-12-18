/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceEndHigherBoundaryKernel

/-!
# Actual native short-exact maps on higher Ext lift quotients

The original third arrow of a native short-complex map preserves the target
Ext lift image by the actual second square. It induces the canonical
source-End quotient map. For actual short exact sequences, the first arrow
transports boundary images and adjacent injection kernels, and both earned
quotient charts commute with those original maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.SourceEnd

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  (M : C) {S T : ShortComplex C} (φ : S ⟶ T) (n : ℕ)

/-- **Original short-complex maps preserve the actual target Ext lift image.**
For actual `M,φ:S→T,n`, the third target Ext map transports a projection lift
to the projection lift of the second target Ext image, by the native second square.

Source: canonical SourceEnd target functor and the actual short-complex second square.
-/
theorem shortExactLiftImage_map :
    ((functor M n).map S.g).hom.range ≤
      (((functor M n).map T.g).hom.range).comap ((functor M n).map φ.τ₃).hom := by
  rintro α ⟨β, rfl⟩
  have hc : (functor M n).map φ.τ₂ ≫ (functor M n).map T.g =
      (functor M n).map S.g ≫ (functor M n).map φ.τ₃ := by
    rw [← Functor.map_comp, φ.comm₂₃, Functor.map_comp]
  exact ⟨((functor M n).map φ.τ₂).hom β,
    congrArg (fun f : object M n S.X₂ ⟶ object M n T.X₃ => f.hom β) hc⟩

/-- **Original short-complex maps induce actual source-End higher lift quotient maps.**
For actual `M,φ:S→T,n`, native quotient mapping uses the original third target
Ext map and the proved projection-lift image containment over `(End M)ᵐᵒᵖ`.

Source: earned original lift-image preservation and native linear quotient mapping.
-/
def shortExactLiftQuotientMap : shortExactLiftQuotient M S n →ₗ[(End M)ᵐᵒᵖ]
    shortExactLiftQuotient M T n :=
  ((functor M n).map S.g).hom.range.mapQ _ ((functor M n).map φ.τ₃).hom
    (shortExactLiftImage_map M φ n)

/-- **Actual higher lift quotient maps retain original third-arrow Ext representatives.**
For actual `M,φ:S→T,n,α`, the quotient image of `[α]` is the native class of
the original third target Ext image, with the actual lift images already quotiented.

Source: native quotient-map representative formula for the original third-arrow Ext map.
-/
theorem shortExactLiftQuotientMap_mk (α : Ext M S.X₃ n) :
    shortExactLiftQuotientMap M φ n (Submodule.Quotient.mk α) =
      Submodule.Quotient.mk (((functor M n).map φ.τ₃).hom α) := rfl

variable (hS : S.ShortExact) (hT : T.ShortExact)

/-- **Original short-exact maps transport the actual native higher boundary image.**
For actual `M,φ:S→T,n,hS,hT`, the first target Ext map sends each original
boundary product to the target boundary of its third-arrow Ext image.

Source: earned native boundary naturality and actual original image witnesses.
-/
def shortExactBoundaryImageMap : (shortExactBoundary M S hS n).hom.range →ₗ[(End M)ᵐᵒᵖ]
    (shortExactBoundary M T hT n).hom.range :=
  LinearMap.codRestrict _
    (((functor M (n + 1)).map φ.τ₁).hom.comp (shortExactBoundary M S hS n).hom.range.subtype)
    (fun α => by
      obtain ⟨β, hβ⟩ := α.property
      exact ⟨((functor M n).map φ.τ₃).hom β,
        (shortExactBoundary_naturality M S hS n hT φ β).trans
          (congrArg ((functor M (n + 1)).map φ.τ₁).hom hβ)⟩)

/-- **The actual higher lift quotient/boundary-image chart is natural for original sequence maps.**
For actual `M,φ:S→T,n,hS,hT,q`, the two chart routes retain the original third
and first target Ext maps, using the actual native extension-class square.

Source: earned quotient/boundary representative formulas and native boundary naturality.
-/
theorem shortExactLiftQuotientEquiv_naturality (q : shortExactLiftQuotient M S n) :
    shortExactLiftQuotientEquiv M T hT n (shortExactLiftQuotientMap M φ n q) =
      shortExactBoundaryImageMap M φ n hS hT (shortExactLiftQuotientEquiv M S hS n q) := by
  refine Quotient.inductionOn' q ?_
  intro α
  apply Subtype.ext
  change (shortExactLiftQuotientEquiv M T hT n
    (Submodule.Quotient.mk (((functor M n).map φ.τ₃).hom α))).val =
      ((functor M (n + 1)).map φ.τ₁).hom
        (shortExactLiftQuotientEquiv M S hS n (Submodule.Quotient.mk α)).val
  rw [shortExactLiftQuotientEquiv_mk, shortExactLiftQuotientEquiv_mk]
  exact shortExactBoundary_naturality M S hS n hT φ α

/-- **Original short-complex maps preserve the adjacent injection's higher Ext kernel.**
For actual `M,φ:S→T,n`, the first target Ext map transports a native injection-
kernel vector using the actual first square, before any short-exact lifting argument.

Source: canonical SourceEnd target functor and the actual first short-complex square.
-/
def shortExactHigherKernelMap : ((functor M (n + 1)).map S.f).hom.ker →ₗ[(End M)ᵐᵒᵖ]
    ((functor M (n + 1)).map T.f).hom.ker :=
  LinearMap.codRestrict _
    (((functor M (n + 1)).map φ.τ₁).hom.comp ((functor M (n + 1)).map S.f).hom.ker.subtype)
    (fun β => by
      have hc : (functor M (n + 1)).map φ.τ₁ ≫ (functor M (n + 1)).map T.f =
          (functor M (n + 1)).map S.f ≫ (functor M (n + 1)).map φ.τ₂ := by
        rw [← Functor.map_comp, φ.comm₁₂, Functor.map_comp]
      have hv := congrArg (fun f : object M (n + 1) S.X₁ ⟶ object M (n + 1) T.X₂ =>
        f.hom β.val) hc
      change ((functor M (n + 1)).map T.f).hom
        (((functor M (n + 1)).map φ.τ₁).hom β.val) = 0
      rw [hv, β.property, map_zero])

/-- **The actual higher quotient/adjacent-kernel chart is natural for original sequence maps.**
For actual `M,φ:S→T,n,hS,hT,q`, the target native injection-kernel vector is
the original first-arrow Ext image of the source quotient chart value.

Source: earned actual kernel quotient representatives and native boundary naturality.
-/
theorem shortExactLiftQuotientKernelEquiv_naturality (q : shortExactLiftQuotient M S n) :
    shortExactLiftQuotientKernelEquiv M T hT n (shortExactLiftQuotientMap M φ n q) =
      shortExactHigherKernelMap M φ n (shortExactLiftQuotientKernelEquiv M S hS n q) := by
  refine Quotient.inductionOn' q ?_
  intro α
  apply Subtype.ext
  change (shortExactLiftQuotientKernelEquiv M T hT n
    (Submodule.Quotient.mk (((functor M n).map φ.τ₃).hom α))).val =
      ((functor M (n + 1)).map φ.τ₁).hom
        (shortExactLiftQuotientKernelEquiv M S hS n (Submodule.Quotient.mk α)).val
  rw [shortExactLiftQuotientKernelEquiv_mk, shortExactLiftQuotientKernelEquiv_mk]
  exact shortExactBoundary_naturality M S hS n hT φ α

end CategoryTheory.Abelian.Ext.SourceEnd
