/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceEndShortExactBoundary
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Actual higher Ext lift-image quotient in the source-End modules

The existing source-End target functor gives the original projection lift
image in `Extⁿ(M,S.X₃)`. Native covariant exactness identifies this submodule
with the degree-raising boundary kernel. Native quotient-kernel/range
equivalence gives the actual boundary-image chart. Zero-degree identity
classes retain the extension class and detect an actual section of `S.g`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.SourceEnd

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  (M : C) (S : ShortComplex C) (hS : S.ShortExact) (n : ℕ)

/-- **Original target Ext lifts give their canonical source-End quotient module.**
For abelian `C` with the displayed Ext world and actual `M,S,n`, the quotient
is `Extⁿ(M,S.X₃)` modulo the existing source-End functor image of `S.g`.

Source: canonical SourceEnd target functor and native linear-map image quotient.
-/
def shortExactLiftQuotient : ModuleCat.{w} (End M)ᵐᵒᵖ :=
  ModuleCat.of (End M)ᵐᵒᵖ
    (object M n S.X₃ ⧸ ((functor M n).map S.g).hom.range)

/-- **The original higher lift quotient is the actual native boundary image.**
For actual `M,S,hS,n`, native covariant exactness proves the lift-image/kernel
identity before the quotient chart is formed over `(End M)ᵐᵒᵖ`.

Source: earned canonical boundary kernel and native quotient-kernel/range equivalence.
-/
def shortExactLiftQuotientEquiv :
    shortExactLiftQuotient M S n ≃ₗ[(End M)ᵐᵒᵖ] (shortExactBoundary M S hS n).hom.range :=
  (Submodule.quotEquivOfEq _ _ (shortExactBoundary_kernel M S hS n).symm).trans
    (shortExactBoundary M S hS n).hom.quotKerEquivRange

/-- **The actual higher lift quotient chart retains each original native boundary value.**
For actual `M,S,hS,n,α`, the quotient class maps to the actual product
`α ; hS.extClass` in the native boundary-image submodule.

Source: native quotient equivalence representatives and the actual Yoneda boundary.
-/
theorem shortExactLiftQuotientEquiv_mk (α : Ext M S.X₃ n) :
    (shortExactLiftQuotientEquiv M S hS n (Submodule.Quotient.mk α)).val =
      (shortExactBoundary M S hS n).hom α := by
  simp only [shortExactLiftQuotientEquiv, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivRange_apply_mk]

/-- **Higher lift quotient zero is the actual native boundary zero condition.**
For actual `M,S,hS,n,α`, the original quotient class is zero iff the native
Yoneda product with the actual short-exact extension class vanishes.

Source: native quotient zero criterion and earned original lift-image/kernel equality.
-/
theorem shortExactLiftQuotient_zero_iff (α : Ext M S.X₃ n) :
    (Submodule.Quotient.mk α : shortExactLiftQuotient M S n) = 0 ↔
      (shortExactBoundary M S hS n).hom α = 0 := by
  rw [Submodule.Quotient.mk_eq_zero, ← shortExactBoundary_kernel] <;> rfl

include hS in
/-- **Higher lift quotient zero is an actual original Ext lift through `S.g`.**
For actual `M,S,hS,n,α`, zero means an original degree `n` class into `S.X₂`
maps to `α` by the actual projection, with no target image assumed as data.

Source: earned higher quotient zero and native covariant Ext lifting criterion.
-/
theorem shortExactLiftQuotient_zero_iff_lift (α : Ext M S.X₃ n) :
    (Submodule.Quotient.mk α : shortExactLiftQuotient M S n) = 0 ↔
      ∃ β : Ext M S.X₂ n, β.comp (Ext.mk₀ S.g) (add_zero n) = α :=
  (shortExactLiftQuotient_zero_iff M S hS n α).trans (shortExactBoundary_zero_iff M S hS n α)

/-- **A nonzero actual native boundary gives a nonzero original higher lift quotient class.**
For actual `M,S,hS,n,α`, the original Yoneda product is nonzero, so native
quotient zero would contradict its earned actual boundary value.

Source: actual higher quotient zero criterion.
-/
theorem shortExactLiftQuotient_nonzero_of_boundary
    (α : Ext M S.X₃ n) (hα : α.comp hS.extClass rfl ≠ 0) :
    (Submodule.Quotient.mk α : shortExactLiftQuotient M S n) ≠ 0 := by
  intro hz
  exact hα ((shortExactLiftQuotient_zero_iff M S hS n α).mp hz)

include hS in
/-- **The difference of two actual projection lifts comes from the original injection.**
For actual `M,S,hS,n,α,β,β'`, the two original lifts have the same projection
class, so their difference is an actual degree `n` injection image.

Source: native original linear subtraction and covariant Ext exactness at the middle term.
-/
theorem shortExactLift_difference
    (α : Ext M S.X₃ n) (β β' : Ext M S.X₂ n)
    (hβ : β.comp (Ext.mk₀ S.g) (add_zero n) = α)
    (hβ' : β'.comp (Ext.mk₀ S.g) (add_zero n) = α) :
    ∃ γ : Ext M S.X₁ n, γ.comp (Ext.mk₀ S.f) (add_zero n) = β - β' := by
  have hz : (β - β').comp (Ext.mk₀ S.g) (add_zero n) = 0 := by
    change ((functor M n).map S.g).hom (β - β') = 0
    rw [map_sub]
    change β.comp (Ext.mk₀ S.g) (add_zero n) - β'.comp (Ext.mk₀ S.g) (add_zero n) = 0
    rw [hβ, hβ', sub_self]
  exact Ext.covariant_sequence_exact₂ (X := M) (hS := hS) (β - β') hz

/-- **The original zero-degree identity class has the actual short-exact extension boundary.**
For actual `S,hS`, the identity of `S.X₃` composes to the original extension
class, with the native degree-zero unit and degree-one normalization retained.

Source: actual native Yoneda identity unit.
-/
theorem shortExactBoundary_identity :
    (shortExactBoundary S.X₃ S hS 0).hom (Ext.mk₀ (𝟙 S.X₃)) = hS.extClass :=
  Ext.mk₀_id_comp hS.extClass

include hS in
/-- **Zero of the original identity lift quotient means an actual section of the projection.**
For actual `S,hS`, the degree-zero Ext lift of the original identity is an
actual morphism `s:S.X₃→S.X₂` with `s≫S.g=𝟙 S.X₃`.

Source: native degree-zero Ext/Hom equivalence and the earned original higher lifting criterion.
-/
theorem shortExactLiftQuotient_identity_zero_iff_section :
    (Submodule.Quotient.mk (Ext.mk₀ (𝟙 S.X₃)) : shortExactLiftQuotient S.X₃ S 0) = 0 ↔
      ∃ s : S.X₃ ⟶ S.X₂, s ≫ S.g = 𝟙 S.X₃ := by
  rw [shortExactLiftQuotient_zero_iff_lift S.X₃ S hS 0]
  constructor
  · rintro ⟨β, hβ⟩
    refine ⟨Ext.homEquiv₀ β, ?_⟩
    have hs := Ext.mk₀_homEquiv₀_apply β
    rw [← hs, Ext.mk₀_comp_mk₀] at hβ
    exact (Ext.mk₀_bijective S.X₃ S.X₃).injective hβ
  · rintro ⟨s, hs⟩
    exact ⟨Ext.mk₀ s, by rw [Ext.mk₀_comp_mk₀, hs]⟩

end CategoryTheory.Abelian.Ext.SourceEnd
