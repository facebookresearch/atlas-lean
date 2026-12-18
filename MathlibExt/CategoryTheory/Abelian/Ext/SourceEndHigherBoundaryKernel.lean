/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceEndHigherLiftQuotient

/-!
# Actual higher Ext boundary image and the adjacent injection kernel

Native covariant Ext exactness identifies the actual degree-raising boundary
image with the kernel of the original injection's target Ext map. The
canonical source-End-linear boundary corestricts onto that full kernel. Its
proved kernel is the original projection-lift image, giving a native quotient
chart onto the adjacent Ext kernel without an expected comparison premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.SourceEnd

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  (M : C) (S : ShortComplex C) (hS : S.ShortExact) (n : ℕ)

/-- **The actual boundary image is the adjacent original injection's higher Ext kernel.**
For actual `M,S,hS,n`, the two native covariant exactness directions retain
the actual products with `hS.extClass` and the original injection `S.f`.

Source: native covariant Ext exactness and the actual boundary/injection zero normalization.
-/
theorem shortExactBoundary_range :
    (shortExactBoundary M S hS n).hom.range = ((functor M (n + 1)).map S.f).hom.ker := by
  apply Submodule.ext
  intro β
  constructor
  · rintro ⟨α, rfl⟩
    exact shortExactBoundary_injection_zero M S hS n α
  · intro hβ
    change β.comp (Ext.mk₀ S.f) (add_zero (n + 1)) = 0 at hβ
    obtain ⟨α, hα⟩ := Ext.covariant_sequence_exact₁ (X := M) (hS := hS) (n₀ := n) β hβ rfl
    exact ⟨α, hα⟩

/-- **The actual source-End boundary corestricts to the full adjacent injection kernel.**
For actual `M,S,hS,n`, the canonical degree-raising boundary retains each
original product as a native injection-kernel vector.

Source: actual boundary/injection zero equation and native linear corestriction.
-/
def shortExactBoundaryToKernel : object M n S.X₃ →ₗ[(End M)ᵐᵒᵖ]
    ((functor M (n + 1)).map S.f).hom.ker :=
  LinearMap.codRestrict _ (shortExactBoundary M S hS n).hom
    (shortExactBoundary_injection_zero M S hS n)

/-- **The actual corestricted boundary is onto the full adjacent higher Ext kernel.**
For actual `M,S,hS,n`, every native injection-kernel class has an original
Ext boundary preimage by covariant exactness, not merely a restricted image witness.

Source: earned boundary-image/kernel equality and native original range witnesses.
-/
theorem shortExactBoundaryToKernel_surjective :
    Function.Surjective (shortExactBoundaryToKernel M S hS n) := by
  intro β
  have hm : β.val ∈ (shortExactBoundary M S hS n).hom.range := by
    rw [shortExactBoundary_range]
    exact β.property
  obtain ⟨α, hα⟩ := hm
  exact ⟨α, Subtype.ext hα⟩

/-- **The actual corestricted boundary kernel is exactly the original projection-lift image.**
For actual `M,S,hS,n`, a native injection-kernel boundary vector is zero iff
its original boundary value is zero, whose full kernel is the native lift image.

Source: native subtype zero and the earned original boundary/lift-image kernel equality.
-/
theorem shortExactBoundaryToKernel_kernel :
    (shortExactBoundaryToKernel M S hS n).ker = ((functor M n).map S.g).hom.range := by
  apply Submodule.ext
  intro α
  rw [← shortExactBoundary_kernel M S hS n]
  change shortExactBoundaryToKernel M S hS n α = 0 ↔ (shortExactBoundary M S hS n).hom α = 0
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

/-- **The actual higher lift quotient is the adjacent original injection's full Ext kernel.**
For actual `M,S,hS,n`, native quotient-kernel equivalence uses the proved
surjective corestriction and its exact original projection-lift kernel.

Source: earned actual corestricted boundary and native quotient-kernel equivalence.
-/
def shortExactLiftQuotientKernelEquiv : shortExactLiftQuotient M S n ≃ₗ[(End M)ᵐᵒᵖ]
    ((functor M (n + 1)).map S.f).hom.ker :=
  (Submodule.quotEquivOfEq _ _ (shortExactBoundaryToKernel_kernel M S hS n).symm).trans
    ((shortExactBoundaryToKernel M S hS n).quotKerEquivOfSurjective
      (shortExactBoundaryToKernel_surjective M S hS n))

/-- **The earned higher kernel chart retains each original Ext boundary value.**
For actual `M,S,hS,n,α`, the quotient representative has the actual native
value `α ; hS.extClass` in the adjacent injection's higher Ext kernel.

Source: native quotient-kernel representative formulas for the actual corestricted boundary.
-/
theorem shortExactLiftQuotientKernelEquiv_mk (α : Ext M S.X₃ n) :
    (shortExactLiftQuotientKernelEquiv M S hS n (Submodule.Quotient.mk α)).val =
      α.comp hS.extClass rfl := by
  simp only [shortExactLiftQuotientKernelEquiv, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk] <;> rfl

end CategoryTheory.Abelian.Ext.SourceEnd
