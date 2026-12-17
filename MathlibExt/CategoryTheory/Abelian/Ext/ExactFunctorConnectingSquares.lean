/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Exact functors commute with the native Ext connecting maps

The native exact-functor map on Ext preserves Yoneda composition and the class
of a short exact sequence. These equations give actual commutative squares for
postcomposition by that class and for the signed contravariant connecting map.
The categories, Hom universes and Ext universes are independent.

The connecting maps are those of the original short exact sequence and its
actual image under the given exact functor.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **An exact functor preserves the original covariant Ext boundary.**
Fix abelian categories $C:\mathrm{Type}\,u_C$ and $D:\mathrm{Type}\,u_D$ with
Hom universes $v_C,v_D$ and Ext universes $w_C,w_D$. Let $F:C\to D$ be additive
and preserve finite limits and colimits. For a short exact sequence $S$, an
object $X:C$, $n,m\in\mathbb N$ with $n+1=m$, and $e\in\operatorname{Ext}^n_C(X,S_3)$,
the native Ext map satisfies $F_*(e;[S])=F_*(e);[F(S)]$ in
$\operatorname{Ext}^m_D(FX,F(S_1))$.

Source: derived here. -/
lemma mapExactFunctor_covariantConnecting {S : ShortComplex C} (hS : S.ShortExact)
    {X : C} {n m : ℕ} (h : n + 1 = m) (e : Ext.{wC} X S.X₃ n) :
    ((e.comp hS.extClass h).mapExactFunctor F : Ext.{wD} (F.obj X) (F.obj S.X₁) m) =
      (e.mapExactFunctor F).comp (hS.map_of_exact F).extClass h := by
  rw [mapExactFunctor_comp, mapExactFunctor_extClass]

/-- **The native covariant boundary gives a commutative square of additive maps.**
Fix abelian $C,D$ with Hom universes $v_C,v_D$, Ext universes $w_C,w_D$, and an
additive $F:C\to D$ preserving finite limits and colimits. For short exact $S$,
$X:C$ and $n+1=m$, let $b_S:e\mapsto e;[S]$ be native Ext postcomposition.
The actual square $F_*\circ b_S=b_{F(S)}\circ F_*$ is an equality of additive maps
$\operatorname{Ext}^n_C(X,S_3)\to\operatorname{Ext}^m_D(FX,F(S_1))$.

Source: derived here. -/
lemma mapExtAddHom_covariantConnecting_square {S : ShortComplex C} (hS : S.ShortExact)
    (X : C) (n m : ℕ) (h : n + 1 = m) :
    (F.mapExtAddHom X S.X₁ m).comp (hS.extClass.postcomp X h) =
      ((hS.map_of_exact F).extClass.postcomp (F.obj X) h).comp
        (F.mapExtAddHom X S.X₃ n) := by
  ext e
  exact mapExactFunctor_covariantConnecting F hS h e

/-- **An exact functor preserves the signed contravariant Ext boundary.**
Fix abelian $C,D$ with Hom universes $v_C,v_D$, Ext universes $w_C,w_D$, and an
additive $F:C\to D$ preserving finite limits and colimits. For short exact $S$,
$Y:C$, $n+1=m$ and $e\in\operatorname{Ext}^n_C(S_1,Y)$, the native boundary is
$\delta_S(e)=(-1)^m[S];e$. Its actual image satisfies
$F_*(\delta_S(e))=\delta_{F(S)}(F_*(e))$ in
$\operatorname{Ext}^m_D(F(S_3),FY)$, with the same integer sign.

Source: derived here. -/
lemma mapExactFunctor_signedConnecting {S : ShortComplex C} (hS : S.ShortExact)
    {Y : C} {n m : ℕ} (h : n + 1 = m) (e : Ext.{wC} S.X₁ Y n) :
    ((Ext.δ hS n m h e).mapExactFunctor F : Ext.{wD} (F.obj S.X₃) (F.obj Y) m) =
      Ext.δ (hS.map_of_exact F) n m h (e.mapExactFunctor F) := by
  simp only [Ext.δ_apply, Units.smul_def]
  change (F.mapExtAddHom S.X₃ Y m)
      ((Int.negOnePow m : ℤ) • hS.extClass.comp e ((Nat.add_comm 1 n).trans h)) =
    (Int.negOnePow m : ℤ) • (hS.map_of_exact F).extClass.comp
      (e.mapExactFunctor F) ((Nat.add_comm 1 n).trans h)
  rw [map_zsmul]
  change (Int.negOnePow m : ℤ) •
      ((hS.extClass.comp e ((Nat.add_comm 1 n).trans h)).mapExactFunctor F) = _
  rw [mapExactFunctor_comp, mapExactFunctor_extClass]

/-- **The signed contravariant boundary gives a commutative square of additive maps.**
Fix abelian $C,D$ with Hom universes $v_C,v_D$, Ext universes $w_C,w_D$, and an
additive $F:C\to D$ preserving finite limits and colimits. For short exact $S$,
$Y:C$ and $n+1=m$, use the native maps
$\delta_S:\operatorname{Ext}^n_C(S_1,Y)\to\operatorname{Ext}^m_C(S_3,Y)$ and
$\delta_{F(S)}$, both defined by $(-1)^m$ times extension-class precomposition.
Then $F_*\circ\delta_S=\delta_{F(S)}\circ F_*$ as additive maps to
$\operatorname{Ext}^m_D(F(S_3),FY)$.

Source: derived here. -/
lemma mapExtAddHom_signedConnecting_square {S : ShortComplex C} (hS : S.ShortExact)
    (Y : C) (n m : ℕ) (h : n + 1 = m) :
    (F.mapExtAddHom S.X₃ Y m).comp (Ext.δ hS n m h) =
      (Ext.δ (hS.map_of_exact F) n m h).comp (F.mapExtAddHom S.X₁ Y n) := by
  ext e
  exact mapExactFunctor_signedConnecting F hS h e

end CategoryTheory.Abelian.Ext
