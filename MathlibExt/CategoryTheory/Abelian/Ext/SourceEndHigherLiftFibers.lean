/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceEndHigherCoefficientNaturality

/-!
# Actual higher Ext lifting fibers

The canonical source-End map of the original projection has kernel exactly
the target Ext image of the injection. Once one actual Ext lift is known,
the other lifts are its translates by that original image. Native sequence
maps and arbitrary source-coefficient precomposition retain those actual
lift equations. No unique injection preimage is assumed in higher degree.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.SourceEnd

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  (M : C) (S : ShortComplex C) (hS : S.ShortExact) (n : ℕ)

/-- **The original injection's target Ext image is killed by the actual projection.**
For actual `M,S,n,γ`, the native degree-zero products of `S.f,S.g` compose
to zero, and the original higher Ext class retains that zero composite.

Source: native short-complex zero and original Yoneda composition normalization.
-/
theorem shortExactProjection_injection_zero (γ : Ext M S.X₁ n) :
    ((functor M n).map S.g).hom (((functor M n).map S.f).hom γ) = 0 := by
  change (γ.comp (Ext.mk₀ S.f) (add_zero n)).comp (Ext.mk₀ S.g) (add_zero n) = 0
  rw [Ext.comp_assoc_of_second_deg_zero, ShortComplex.ext_mk₀_f_comp_ext_mk₀_g]
  exact Ext.comp_zero γ S.X₃ 0 n (add_zero n)

include hS in
/-- **The actual projection's higher Ext kernel is the original injection's target Ext image.**
For actual `M,S,hS,n`, both native covariant exactness directions are expressed
as an equality of canonical source-End submodules.

Source: native covariant Ext exactness and the actual original zero composite.
-/
theorem shortExactProjection_kernel :
    ((functor M n).map S.g).hom.ker = ((functor M n).map S.f).hom.range := by
  apply Submodule.ext
  intro β
  constructor
  · intro hβ
    change β.comp (Ext.mk₀ S.g) (add_zero n) = 0 at hβ
    exact Ext.covariant_sequence_exact₂ (X := M) (hS := hS) β hβ
  · rintro ⟨γ, rfl⟩
    exact shortExactProjection_injection_zero M S n γ

include hS in
/-- **All other actual higher Ext lifts differ from one lift by the original injection image.**
For actual `M,S,hS,n,α,β,β'`, the actual lift `β` makes the lift condition for
`β'` equivalent to membership of `β'-β` in the original injection's target Ext image.

Source: actual projection kernel/image equality and native original lift subtraction.
-/
theorem shortExactLift_fiber_iff
    (α : Ext M S.X₃ n) (β β' : Ext M S.X₂ n)
    (hβ : ((functor M n).map S.g).hom β = α) :
    ((functor M n).map S.g).hom β' = α ↔
      β' - β ∈ ((functor M n).map S.f).hom.range := by
  rw [← shortExactProjection_kernel M S hS n]
  change ((functor M n).map S.g).hom β' = α ↔
    ((functor M n).map S.g).hom (β' - β) = 0
  rw [map_sub, hβ, sub_eq_zero]

include hS in
/-- **Vanishing of the actual injection image makes original higher Ext lifts unique.**
For actual `M,S,hS,n`, if the native target Ext image of `S.f` is zero, two
actual lifts of the same original projection class agree by their source difference.

Source: earned original higher Ext lift-fiber criterion and native zero-submodule membership.
-/
theorem shortExactLift_unique_of_image_zero
    (hz : ((functor M n).map S.f).hom.range = ⊥)
    (α : Ext M S.X₃ n) (β β' : Ext M S.X₂ n)
    (hβ : ((functor M n).map S.g).hom β = α)
    (hβ' : ((functor M n).map S.g).hom β' = α) : β' = β := by
  have hm := (shortExactLift_fiber_iff M S hS n α β β' hβ).mp hβ'
  rw [hz] at hm
  exact sub_eq_zero.mp hm

/-- **Original short-complex maps transport actual higher Ext lifts.**
For actual `M,S,n,φ:S→T,α,β`, the native second and third target Ext maps
retain the actual original projection-lift equation by the original second square.

Source: canonical SourceEnd target functor and actual short-complex second square.
-/
theorem shortExactLift_map
    {T : ShortComplex C} (φ : S ⟶ T) (α : Ext M S.X₃ n) (β : Ext M S.X₂ n)
    (hβ : ((functor M n).map S.g).hom β = α) :
    ((functor M n).map T.g).hom (((functor M n).map φ.τ₂).hom β) =
      ((functor M n).map φ.τ₃).hom α := by
  have hc : (functor M n).map φ.τ₂ ≫ (functor M n).map T.g =
      (functor M n).map S.g ≫ (functor M n).map φ.τ₃ := by
    rw [← Functor.map_comp, φ.comm₂₃, Functor.map_comp]
  have hv := congrArg (fun f : object M n S.X₂ ⟶ object M n T.X₃ => f.hom β) hc
  change ((functor M n).map T.g).hom (((functor M n).map φ.τ₂).hom β) = _
  rw [hv, hβ]

/-- **Arbitrary source-coefficient precomposition retains actual higher Ext lifts.**
For actual `M,S,n,u:M'→M,α,β`, the original degree-zero source product commutes
with the projection target product, preserving the actual lift equation additively.

Source: native Yoneda associativity with actual source and target degree-zero morphisms.
-/
theorem shortExactLift_precomp
    {M' : C} (u : M' ⟶ M) (α : Ext M S.X₃ n) (β : Ext M S.X₂ n)
    (hβ : β.comp (Ext.mk₀ S.g) (add_zero n) = α) :
    ((Ext.mk₀ u).comp β (zero_add n)).comp (Ext.mk₀ S.g) (add_zero n) =
      (Ext.mk₀ u).comp α (zero_add n) := by
  have he := Ext.comp_assoc (Ext.mk₀ u) β (Ext.mk₀ S.g)
    (zero_add n) (add_zero n) (by simp)
  rw [hβ] at he
  exact he

end CategoryTheory.Abelian.Ext.SourceEnd
