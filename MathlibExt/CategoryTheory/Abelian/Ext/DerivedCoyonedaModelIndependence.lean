/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.DerivedCoyoneda

/-!
# The existing derived-Coyoneda comparison is independent of the injective model

The canonical all-degree comparison already identifies
$R^n\operatorname{Hom}(T,X)$ with native $\operatorname{Ext}^n(T,X)$.
Its supplied-resolution reader is independent of the supplied injective
resolution: apply the existing reader naturality to a native resolution lift
of the identity of $X$.

The same argument identifies every supplied-resolution reader with the
canonical natural comparison. No equality of chosen resolutions, chosen
resolution isomorphism, or derived comparison outcome is a premise.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.DerivedCoyoneda

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasInjectiveResolutions C] [HasExt.{v} C]

/-- **Every supplied injective resolution gives the same original Ext reader.**
Fix an abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$,
$\mathrm{HasInjectiveResolutions}\ C$ and $\mathrm{HasExt}^{v}\ C$. Fix $T,X:C$, $n:\mathbb N$,
and $I,J:\mathrm{InjectiveResolution}\ X$. Write
$\Phi_I,\Phi_J:R^n\operatorname{Hom}(T,-)(X)\simeq_+\operatorname{Ext}^n(T,X)$ for their
readers, and let $a$ lie in the source.

For two actual resolutions $I,J$ of $X$, their readers
$R^n\operatorname{Hom}(T,X)\to\operatorname{Ext}^n(T,X)$ agree pointwise.

Source: derived here. -/
lemma rightDerivedCoyonedaObjAddEquiv_independent (T : C) {X : C}
    (I J : InjectiveResolution X) (n : ℕ)
    (a : ((preadditiveCoyoneda.obj (Opposite.op T)).rightDerived n).obj X) :
    rightDerivedCoyonedaObjAddEquiv T I n a =
      rightDerivedCoyonedaObjAddEquiv T J n a := by
  let φ := InjectiveResolution.descHom (𝟙 X) I J
  have h := rightDerivedCoyonedaObjAddEquiv_naturality T I n J φ a
  simpa only [Functor.map_id, Abelian.Ext.comp_mk₀_id] using h.symm

/-- **The original additive reader does not depend on the injective resolution.**
Fix an abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$,
$\mathrm{HasInjectiveResolutions}\ C$ and $\mathrm{HasExt}^{v}\ C$. Fix $T,X:C$, $n:\mathbb N$,
and $I,J:\mathrm{InjectiveResolution}\ X$. Their additive readers are
$\Phi_I,\Phi_J:R^n\operatorname{Hom}(T,-)(X)\simeq_+\operatorname{Ext}^n(T,X)$; the result is
$\Phi_I=\Phi_J$.

The two additive equivalences for $I,J$ are equal as functions and maps.

Source: derived here. -/
lemma rightDerivedCoyonedaObjAddEquiv_eq (T : C) {X : C}
    (I J : InjectiveResolution X) (n : ℕ) :
    rightDerivedCoyonedaObjAddEquiv T I n = rightDerivedCoyonedaObjAddEquiv T J n := by
  ext a
  exact rightDerivedCoyonedaObjAddEquiv_independent T I J n a

/-- **Every actual injective-model reader equals the existing canonical component.**
Fix an abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$,
$\mathrm{HasInjectiveResolutions}\ C$ and $\mathrm{HasExt}^{v}\ C$. Fix $T,X:C$, $n:\mathbb N$,
$I:\mathrm{InjectiveResolution}\ X$ and $a\in R^n\operatorname{Hom}(T,-)(X)$. Let $\Phi_I$ be
its additive reader and $\kappa_T^n$ the natural comparison; then $\Phi_I(a)=\kappa_T^n(X)(a)$.

For the original all-degree natural comparison $\kappa_T^n$,
$\kappa_T^n(X)(a)$ is the same reader computed using any supplied $I$.

Source: derived here. -/
lemma rightDerivedCoyonedaObjAddEquiv_eq_canonical (T : C) {X : C}
    (I : InjectiveResolution X) (n : ℕ)
    (a : ((preadditiveCoyoneda.obj (Opposite.op T)).rightDerived n).obj X) :
    rightDerivedCoyonedaObjAddEquiv T I n a =
      ((Abelian.rightDerivedCoyonedaIsoExtFunctorObj T n).app X).hom a := by
  change rightDerivedCoyonedaObjAddEquiv T I n a =
    rightDerivedCoyonedaObjAddEquiv T (injectiveResolution X) n a
  exact rightDerivedCoyonedaObjAddEquiv_independent T I (injectiveResolution X) n a

/-- **The inverse canonical reader is the inverse of any original model reader.**
Fix an abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$,
$\mathrm{HasInjectiveResolutions}\ C$ and $\mathrm{HasExt}^{v}\ C$. Fix $T,X:C$, $n:\mathbb N$,
$I:\mathrm{InjectiveResolution}\ X$ and $e\in\operatorname{Ext}^n(T,X)$. If $\Phi_I$ is its
additive reader and $\kappa_T^n$ the comparison, then $\Phi_I^{-1}(e)=\kappa_T^n(X)^{-1}(e)$.

For $e\in\operatorname{Ext}^n(T,X)$, its canonical preimage in the derived
representable object is computed using any supplied injective resolution $I$.

Source: derived here. -/
lemma rightDerivedCoyonedaObjAddEquiv_symm_eq_canonical (T : C) {X : C}
    (I : InjectiveResolution X) (n : ℕ) (e : Abelian.Ext T X n) :
    (rightDerivedCoyonedaObjAddEquiv T I n).symm e =
      ((Abelian.rightDerivedCoyonedaIsoExtFunctorObj T n).app X).inv e := by
  change (rightDerivedCoyonedaObjAddEquiv T I n).symm e =
    (rightDerivedCoyonedaObjAddEquiv T (injectiveResolution X) n).symm e
  rw [rightDerivedCoyonedaObjAddEquiv_eq T I (injectiveResolution X) n]

end CategoryTheory.DerivedCoyoneda
