/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceEndHigherLiftNaturality
public import Mathlib.Algebra.Homology.ShortComplex.Preadditive

/-!
# Original-map laws for canonical higher Ext lift quotients

The coordinate quotient maps of the existing SourceEnd target functor retain
original identity, composition, and addition. They give an additive
quotient-coordinate functor on short complexes, with the original native Ext
functor and source action reused. Actual short exact sequences additionally
have the boundary-image and adjacent-kernel charts already proved.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.SourceEnd

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (M : C) (n : ℕ)

/-- **The actual higher lift quotient map retains the original short-complex identity.**
For actual `M,n,S,q`, the original third arrow is `𝟙 S.X₃`, whose canonical
source-End target Ext map fixes every original quotient representative.

Source: canonical SourceEnd target functor identity and native quotient representatives.
-/
theorem shortExactLiftQuotientMap_id (S : ShortComplex C) (q : shortExactLiftQuotient M S n) :
    shortExactLiftQuotientMap M (𝟙 S) n q = q := by
  refine Quotient.inductionOn' q ?_
  intro α
  change Submodule.Quotient.mk (((functor M n).map (𝟙 S.X₃)).hom α) = Submodule.Quotient.mk α
  rw [Functor.map_id] <;> rfl

/-- **The actual higher lift quotient maps retain original ordered composition.**
For actual `M,n,φ:S→T,ψ:T→U,q`, the original third target Ext representative
follows first `φ.τ₃` and then `ψ.τ₃` in the canonical quotient coordinates.

Source: canonical SourceEnd target functor composition and native quotient representatives.
-/
theorem shortExactLiftQuotientMap_comp
    {S T U : ShortComplex C} (φ : S ⟶ T) (ψ : T ⟶ U) (q : shortExactLiftQuotient M S n) :
    shortExactLiftQuotientMap M (φ ≫ ψ) n q =
      shortExactLiftQuotientMap M ψ n (shortExactLiftQuotientMap M φ n q) := by
  refine Quotient.inductionOn' q ?_
  intro α
  change Submodule.Quotient.mk (((functor M n).map (φ.τ₃ ≫ ψ.τ₃)).hom α) =
    Submodule.Quotient.mk (((functor M n).map ψ.τ₃).hom (((functor M n).map φ.τ₃).hom α))
  rw [Functor.map_comp] <;> rfl

/-- **The actual higher lift quotient maps retain addition of original short-complex maps.**
For actual `M,n,φ,ψ:S→T,q`, native Ext target-map additivity and original third
coordinate addition give the sum of the actual two quotient images.

Source: native Yoneda addition, the reused SourceEnd target maps, and linear quotient projection.
-/
theorem shortExactLiftQuotientMap_add
    {S T : ShortComplex C} (φ ψ : S ⟶ T) (q : shortExactLiftQuotient M S n) :
    shortExactLiftQuotientMap M (φ + ψ) n q =
      shortExactLiftQuotientMap M φ n q + shortExactLiftQuotientMap M ψ n q := by
  letI : (functor M n).Additive := {
    map_add := by
      intro Y Z f g
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro α
      change α.comp (Ext.mk₀ (f + g)) (add_zero n) =
        α.comp (Ext.mk₀ f) (add_zero n) + α.comp (Ext.mk₀ g) (add_zero n)
      rw [Ext.mk₀_add, Ext.comp_add] }
  refine Quotient.inductionOn' q ?_
  intro α
  change ((functor M n).map T.g).hom.range.mkQ
      (((functor M n).map (φ.τ₃ + ψ.τ₃)).hom α) =
    ((functor M n).map T.g).hom.range.mkQ (((functor M n).map φ.τ₃).hom α) +
      ((functor M n).map T.g).hom.range.mkQ (((functor M n).map ψ.τ₃).hom α)
  rw [Functor.map_add]
  exact map_add _ _ _

/-- **Canonical higher target-lift quotients form an original-short-complex coordinate functor.**
For actual `M,n`, objects are the projection-image quotients of the existing
SourceEnd target functor; maps are their earned original third-arrow quotient maps.

Source: actual coordinate quotient maps and proved original identity/composition laws.
-/
def shortExactLiftQuotientFunctor : ShortComplex C ⥤ ModuleCat.{w} (End M)ᵐᵒᵖ where
  obj S := shortExactLiftQuotient M S n
  map φ := ModuleCat.ofHom (shortExactLiftQuotientMap M φ n)
  map_id S := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact shortExactLiftQuotientMap_id M n S
  map_comp φ ψ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact shortExactLiftQuotientMap_comp M n φ ψ

/-- **The actual higher lift quotient-coordinate functor is additive.**
For actual `M,n`, its original map on `φ+ψ` is the sum of its maps on `φ,ψ`,
using the original native Ext target action and quotient representatives.

Source: earned coordinate quotient-map addition and native additive-functor class.
-/
instance shortExactLiftQuotientFunctor_additive : (shortExactLiftQuotientFunctor M n).Additive where
  map_add {S T φ ψ} := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact shortExactLiftQuotientMap_add M n φ ψ

end CategoryTheory.Abelian.Ext.SourceEnd
