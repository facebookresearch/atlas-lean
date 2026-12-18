/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.SourceFunctorTransformationNaturality

/-!
# Exact-functor transformations on actual coefficient-source families

Let `η : V ⟶ U ⋙ F` be an original family of source maps and let
`τ : F ⟶ G` be an arbitrary transformation between exact additive functors.
The actual composite `η ≫ Functor.whiskerLeft U τ` has components
`η_i ≫ τ_(U i)`.
Native change, index naturality and the original coefficient-source squares
all follow these components, with no invertibility of `η` or `τ`.

The new results use the already-native whiskering and Ext maps. They define
no source-family, coefficient-action or refinement factory.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext.TransformationInterchange

universe uI vI uC vC wC uD vD wD uA uB

variable {I : Type uI} [Category.{vI} I]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (τ : F ⟶ G) (U : I ⥤ C) (V : I ⥤ D) (η : V ⟶ U ⋙ F)

/-- **An arbitrary functor transformation intertwines the actual indexed Ext changes.**
For `α : Ext (U i) Z n` and `g : G Z ⟶ T`, the `F` change
with target `τ_Z ≫ g` equals the `G` change with source `η_i ≫ τ_(U i)`.
The categories have independent object, Hom and Ext universes.

\(\Phi_{F, \eta}^{g\circ\tau_Z}= \Phi_{G, \tau U\circ\eta}^{g}\).

Source: derived here.
-/
theorem native_source_family_transformation {i : I} {Z : C} {T : D} {n : ℕ}
    (α : Ext.{wC} (U.obj i) Z n) (g : G.obj Z ⟶ T) :
    ((mk₀ (η.app i)).comp (α.mapExactFunctor F) (zero_add n)).comp
        (mk₀ (τ.app Z ≫ g)) (add_zero n) =
      ((mk₀ ((η ≫ CategoryTheory.Functor.whiskerLeft U τ).app i)).comp
        (α.mapExactFunctor G) (zero_add n)).comp (mk₀ g) (add_zero n) := by
  simpa only [NatTrans.comp_app, CategoryTheory.Functor.whiskerLeft_app] using
    native_change_transformation τ α (η.app i) g

variable {A : Type uA} [Ring A] {B : Type uB} [Ring B]
  (θ : A →+* End U) (σ : B →+* End V) (χ : A →+* B)
  (hη : ∀ a : A, (σ (χ a)).asHom ≫ η =
    η ≫ CategoryTheory.Functor.whiskerRight (θ a).asHom F)

/-- **An arbitrary functor transformation transports the original natural coefficient square.**
For rings `A,B`, actual End representations `θ,σ` on `U,V`, and scalar
map `χ`, the original coefficient square for `η` gives the square for
`η ≫ whiskerLeft U τ`; no coefficient End value must commute with an inverse.

\((\tau U\circ\eta)\circ\sigma(\chi a)= G(\theta a)\circ(\tau U\circ\eta)\).

Source: derived here.
-/
include hη in
theorem source_family_coefficient_transformation (a : A) :
    (σ (χ a)).asHom ≫ (η ≫ CategoryTheory.Functor.whiskerLeft U τ) =
      (η ≫ CategoryTheory.Functor.whiskerLeft U τ) ≫
        CategoryTheory.Functor.whiskerRight (θ a).asHom G := by
  apply NatTrans.ext
  funext i
  exact native_source_coefficient_square_transformation τ
    ((((evaluation I C).obj i).mapEndRingHom U).comp θ)
    ((((evaluation I D).obj i).mapEndRingHom V).comp σ) χ (η.app i)
    (coefficient_source_square_evaluation F U V η θ σ χ hη i) a

/-- **The transformed natural coefficient square survives any original ring restriction.**
For a ring `S`, a ring homomorphism `κ : S → A` and `s : S`, the
actual transformed family has coefficients `θ(κs)` and `σ(χ(κs))`.

\((\tau U\circ\eta)\circ\sigma(\chi(\kappa s))= G(\theta(\kappa s))\circ(\tau U\circ\eta)\).

Source: derived here.
-/
include hη in
theorem source_family_coefficient_transformation_restriction {S : Type*} [Ring S]
    (κ : S →+* A) (s : S) :
    (σ ((χ.comp κ) s)).asHom ≫ (η ≫ CategoryTheory.Functor.whiskerLeft U τ) =
      (η ≫ CategoryTheory.Functor.whiskerLeft U τ) ≫
        CategoryTheory.Functor.whiskerRight ((θ.comp κ) s).asHom G :=
  source_family_coefficient_transformation τ U V η θ σ χ hη (κ s)

end CategoryTheory.Abelian.Ext.TransformationInterchange
