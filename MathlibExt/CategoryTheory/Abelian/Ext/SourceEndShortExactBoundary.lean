/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceEndModule
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Native short-exact Ext boundaries in the canonical source-End modules

Right Yoneda composition with the actual extension class of a native short
exact sequence gives a degree-raising morphism of the existing SourceEnd
modules. Its kernel is exactly the original target-lift image by the native
covariant long exact sequence. The coefficient ring is the opposite of the
actual source End ring; no action of an unrelated module coefficient ring is
assumed, and no new Ext functor or source action factory is introduced.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.SourceEnd

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  (M : C) (S : ShortComplex C) (hS : S.ShortExact) (n : ℕ)

/-- **The actual short-exact extension class gives a canonical source-End-linear boundary.**
For abelian `C` with the displayed Ext universe, actual `M,S,hS,n`, the boundary
sends `α` to `α ; hS.extClass`, from degree `n` to `n+1` over `(End M)ᵐᵒᵖ`.

Source: native Yoneda composition, actual extension class, and the canonical SourceEnd modules.
-/
def shortExactBoundary : object M n S.X₃ ⟶ object M (n + 1) S.X₁ :=
  ModuleCat.ofHom {
    toFun := fun α => α.comp hS.extClass rfl
    map_add' := fun α β => Ext.add_comp α β hS.extClass rfl
    map_smul' := fun a α => by
      change ((Ext.mk₀ a.unop.asHom).comp α (zero_add n)).comp hS.extClass rfl =
        (Ext.mk₀ a.unop.asHom).comp (α.comp hS.extClass rfl) (zero_add (n + 1))
      exact Ext.comp_assoc (Ext.mk₀ a.unop.asHom) α hS.extClass (zero_add n) rfl (by simp) }

/-- **The canonical source-End boundary retains actual native Yoneda products.**
For actual `M,S,hS,n,α`, its underlying Ext value is the original
degree-raising product `α ; hS.extClass`.

Source: the actual native composition map in the canonical source-End module morphism.
-/
theorem shortExactBoundary_apply (α : Ext M S.X₃ n) :
    (shortExactBoundary M S hS n).hom α = α.comp hS.extClass rfl := rfl

/-- **The actual boundary kills every original Ext lift through the short-exact projection.**
For actual `M,S,hS,n,β`, composing the original lift image with the extension
class is zero, using the native short-exact projection/class normalization.

Source: native Yoneda associativity and actual `comp_extClass`.
-/
theorem shortExactBoundary_lift_zero (β : Ext M S.X₂ n) :
    (shortExactBoundary M S hS n).hom (β.comp (Ext.mk₀ S.g) (add_zero n)) = 0 := by
  change (β.comp (Ext.mk₀ S.g) (add_zero n)).comp hS.extClass rfl = 0
  rw [Ext.comp_assoc_of_second_deg_zero, ShortComplex.ShortExact.comp_extClass]
  exact Ext.comp_zero β S.X₁ 1 (n + 1) rfl

/-- **Boundary zero is exactly an original native Ext lift through the projection.**
For actual `M,S,hS,n,α`, zero means an actual `β∈Extⁿ(M,S.X₂)` maps to `α`
by right composition with the original projection `S.g`.

Source: native covariant Ext exactness and the earned original lift-image zero equation.
-/
theorem shortExactBoundary_zero_iff (α : Ext M S.X₃ n) :
    (shortExactBoundary M S hS n).hom α = 0 ↔
      ∃ β : Ext M S.X₂ n, β.comp (Ext.mk₀ S.g) (add_zero n) = α := by
  constructor
  · intro hα
    exact Ext.covariant_sequence_exact₃ (X := M) (hS := hS) α rfl hα
  · rintro ⟨β, rfl⟩
    exact shortExactBoundary_lift_zero M S hS n β

/-- **The canonical boundary kernel is the original source-End-linear target-lift image.**
For actual `M,S,hS,n`, the native submodule equality is the image of the
existing SourceEnd functor map of `S.g`, with no expected image isomorphism supplied.

Source: actual native Ext lifting criterion and the canonical SourceEnd target functor.
-/
theorem shortExactBoundary_kernel :
    (shortExactBoundary M S hS n).hom.ker = ((functor M n).map S.g).hom.range := by
  apply Submodule.ext
  intro α
  change (shortExactBoundary M S hS n).hom α = 0 ↔ _
  rw [shortExactBoundary_zero_iff] <;> rfl

/-- **The actual native boundary is killed by the original short-exact injection.**
For actual `M,S,hS,n,α`, its degree `n+1` product followed by `S.f` is zero,
using the actual extension-class/injection normalization.

Source: native Yoneda associativity and actual `extClass_comp`.
-/
theorem shortExactBoundary_injection_zero (α : Ext M S.X₃ n) :
    ((functor M (n + 1)).map S.f).hom ((shortExactBoundary M S hS n).hom α) = 0 := by
  change (α.comp hS.extClass rfl).comp (Ext.mk₀ S.f) (add_zero (n + 1)) = 0
  rw [Ext.comp_assoc_of_third_deg_zero, ShortComplex.ShortExact.extClass_comp]
  exact Ext.comp_zero α S.X₂ 1 (n + 1) rfl

/-- **The actual boundary is natural for arbitrary original source-coefficient morphisms.**
For actual `M,S,hS,n,u:M'→M`, precomposition by `u` commutes with the native
degree-raising product; no scalar map between the two End rings is asserted.

Source: native Yoneda associativity with the actual degree-zero source morphism.
-/
theorem shortExactBoundary_precomp
    {M' : C} (u : M' ⟶ M) (α : Ext M S.X₃ n) :
    (shortExactBoundary M' S hS n).hom ((Ext.mk₀ u).comp α (zero_add n)) =
      (Ext.mk₀ u).comp ((shortExactBoundary M S hS n).hom α) (zero_add (n + 1)) :=
  Ext.comp_assoc (Ext.mk₀ u) α hS.extClass (zero_add n) rfl (by simp)

/-- **The actual canonical boundary is natural for native short-exact sequence maps.**
For actual `M,S,hS,n,T,hT,φ:S→T`, the original third and first arrows induce
the degree `n` and `n+1` target Ext maps in the earned boundary square.

Source: actual native extension-class naturality and Yoneda associativity.
-/
theorem shortExactBoundary_naturality
    {T : ShortComplex C} (hT : T.ShortExact) (φ : S ⟶ T) (α : Ext M S.X₃ n) :
    (shortExactBoundary M T hT n).hom (((functor M n).map φ.τ₃).hom α) =
      ((functor M (n + 1)).map φ.τ₁).hom ((shortExactBoundary M S hS n).hom α) := by
  change (α.comp (Ext.mk₀ φ.τ₃) (add_zero n)).comp hT.extClass rfl =
    (α.comp hS.extClass rfl).comp (Ext.mk₀ φ.τ₁) (add_zero (n + 1))
  rw [Ext.comp_assoc_of_second_deg_zero,
    ← ShortComplex.ShortExact.extClass_naturality hS hT φ,
    ← Ext.comp_assoc_of_third_deg_zero]

end CategoryTheory.Abelian.Ext.SourceEnd
