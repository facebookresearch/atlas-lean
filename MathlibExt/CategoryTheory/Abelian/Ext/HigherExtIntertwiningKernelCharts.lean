/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.HigherExtIntertwiningLiftQuotient

/-!
# Actual coefficient-linear higher kernel charts

The checked source coefficient intertwiners refine native Ext precomposition
on the adjacent injection kernels. The original target projection square
proves actual kernel membership; scalar preservation is inherited from the
constructed native source refinement. The earned higher quotient/kernel chart
commutes with those coefficient-linear maps after native scalar restriction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.SourceEnd

universe u v w uB

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {B : Type uB} [Ring B] {M M' : C}
  (θ : B →+* (End M)ᵐᵒᵖ) (θ' : B →+* (End M')ᵐᵒᵖ) (u : M' ⟶ M)
  (hu : ∀ b : B, (θ' b).unop.asHom ≫ u = u ≫ (θ b).unop.asHom)
  (S : ShortComplex C) (n : ℕ)

/-- **Actual coefficient source intertwiners give a linear map of the adjacent higher Ext kernels.**
For actual `θ,θ',u,hu,S,n`, native source precomposition preserves the original
injection's higher Ext kernel, and the checked scalar law restricts to that actual kernel.

Source: native source/target Yoneda associativity and actual coefficient-linear precomposition.
-/
def coefficientHigherKernelPrecomposition :
    (ModuleCat.restrictScalars θ).obj
        (ModuleCat.of (End M)ᵐᵒᵖ ((functor M (n + 1)).map S.f).hom.ker) ⟶
      (ModuleCat.restrictScalars θ').obj
        (ModuleCat.of (End M')ᵐᵒᵖ ((functor M' (n + 1)).map S.f).hom.ker) :=
  ModuleCat.ofHom {
    toFun := fun β => ⟨(Ext.mk₀ u).comp β.val (zero_add (n + 1)), by
      have hβ : β.val.comp (Ext.mk₀ S.f) (add_zero (n + 1)) = 0 := β.property
      change ((Ext.mk₀ u).comp β.val (zero_add (n + 1))).comp
        (Ext.mk₀ S.f) (add_zero (n + 1)) = 0
      rw [Ext.comp_assoc_of_third_deg_zero, hβ]
      exact Ext.comp_zero (Ext.mk₀ u) S.X₂ (n + 1) (n + 1) (zero_add (n + 1))⟩
    map_add' := fun α β => Subtype.ext (Ext.comp_add (Ext.mk₀ u) α.val β.val (zero_add (n + 1)))
    map_smul' := fun b β => Subtype.ext
      ((coefficientPrecomposition θ θ' u hu S.X₁ (n + 1)).hom.map_smul b β.val) }

/-- **The actual coefficient-linear higher kernel map retains native source product values.**
For actual `θ,θ',u,hu,S,n,β`, its underlying adjacent-kernel vector is the
native source product `mk₀(u) ; β.val`, not a separately supplied kernel comparison.

Source: the native source product in the checked coefficient-linear higher kernel map.
-/
theorem coefficientHigherKernelPrecomposition_val
    (β : ((functor M (n + 1)).map S.f).hom.ker) :
    ((coefficientHigherKernelPrecomposition θ θ' u hu S n).hom β).val =
      (Ext.mk₀ u).comp β.val (zero_add (n + 1)) := rfl

/-- **The coefficient-linear higher quotient/kernel square retains the earned native chart.**
For actual `θ,θ',u,hu,S,hS,n`, native scalar restriction maps the original
quotient/kernel chart, and the actual coefficient source refinements commute with it.

Source: reviewed higher quotient/kernel source naturality and checked coefficient-linear maps.
-/
theorem coefficientLiftQuotientKernelEquiv_naturality (hS : S.ShortExact) :
    (ModuleCat.restrictScalars θ).map
        (ModuleCat.ofHom (shortExactLiftQuotientKernelEquiv M S hS n).toLinearMap) ≫
          coefficientHigherKernelPrecomposition θ θ' u hu S n =
      coefficientLiftPrecomposition θ θ' u hu S n ≫
        (ModuleCat.restrictScalars θ').map
          (ModuleCat.ofHom (shortExactLiftQuotientKernelEquiv M' S hS n).toLinearMap) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  apply Subtype.ext
  exact (shortExactLiftQuotientKernelEquiv_precomp M S n u hS q).symm

/-- **The actual coefficient-linear higher boundary range has the original source image value.**
For actual `θ,θ',u,hu,S,hS,n,α`, the constructed image refinement acts on the
original boundary of `α` by the target boundary of its native source image.

Source: native boundary source naturality and the actual checked coefficient refinement.
-/
theorem coefficientBoundaryImagePrecomposition_image (hS : S.ShortExact)
    (α : Ext M S.X₃ n) :
    ((coefficientBoundaryImagePrecomposition θ θ' u hu S n hS).hom
      ((shortExactBoundary M S hS n).hom.rangeRestrict α)).val =
      (shortExactBoundary M' S hS n).hom
        ((coefficientPrecomposition θ θ' u hu S.X₃ n).hom α) := by
  exact (shortExactBoundary_precomp M S hS n u α).symm

end CategoryTheory.Abelian.Ext.SourceEnd
