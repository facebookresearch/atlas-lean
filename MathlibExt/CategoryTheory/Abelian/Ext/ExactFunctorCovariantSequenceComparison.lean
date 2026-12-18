/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ExactFunctorExtBifunctorComparison
public import MathlibExt.CategoryTheory.Abelian.Ext.ExactFunctorConnectingSquares
public import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# An actual comparison of the native five-arrow covariant Ext sequences

The bifunctor comparison gives the six native Ext maps in two consecutive degrees.
Its naturality proves the four ordinary-arrow squares, and the actual connecting
transport law proves the central square. The result is a morphism of the existing
native sequences, with the original degree and connecting-target components.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian

universe uC vC uD vD w

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{w} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{w} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **An exact functor compares the original native covariant Ext sequences.**
Fix abelian $C:\mathrm{Type}\,u_C$, $D:\mathrm{Type}\,u_D$ with independent Hom
universes $v_C,v_D$ and common Ext universe $w$. Let additive $F:C\to D$
preserve finite limits and colimits. For short exact $S$ in $C$, $X:C$ and
$n+1=m$, the six native maps $F_*:\operatorname{Ext}^r_C(X,S_i)\to
\operatorname{Ext}^r_D(FX,F(S_i))$, $r=n,m$, give a morphism of the original
five-arrow sequences. The central arrow is postcomposition by $[S]$ and $[F(S)]$.

Source: derived here. -/
def exactFunctor_covariantSequence_map (X : C) {S : ShortComplex C}
    (hS : S.ShortExact) (n m : ℕ) (h : n + 1 = m) :
    Ext.covariantSequence X hS n m h ⟶
      Ext.covariantSequence (F.obj X) (hS.map_of_exact F) n m h :=
  ComposableArrows.homMk₅
    (((exactFunctorExtBifunctorComparison F n).app (Opposite.op X)).app S.X₁)
    (((exactFunctorExtBifunctorComparison F n).app (Opposite.op X)).app S.X₂)
    (((exactFunctorExtBifunctorComparison F n).app (Opposite.op X)).app S.X₃)
    (((exactFunctorExtBifunctorComparison F m).app (Opposite.op X)).app S.X₁)
    (((exactFunctorExtBifunctorComparison F m).app (Opposite.op X)).app S.X₂)
    (((exactFunctorExtBifunctorComparison F m).app (Opposite.op X)).app S.X₃)
    (((exactFunctorExtBifunctorComparison F n).app (Opposite.op X)).naturality S.f)
    (((exactFunctorExtBifunctorComparison F n).app (Opposite.op X)).naturality S.g)
    (by
      apply AddCommGrpCat.hom_ext
      ext e : 1
      exact Ext.mapExactFunctor_covariantConnecting F hS h e)
    (((exactFunctorExtBifunctorComparison F m).app (Opposite.op X)).naturality S.f)
    (((exactFunctorExtBifunctorComparison F m).app (Opposite.op X)).naturality S.g)

/-- **The initial sequence-comparison component is the original source-group map.**
Fix abelian $C,D$ with Hom universes $v_C,v_D$ and common Ext universe $w$.
For additive exact $F:C\to D$, short exact $S$, $X:C$ and $n+1=m$,
component zero is the native degree-$n$ map
$F_*:\operatorname{Ext}^n_C(X,S_1)\to\operatorname{Ext}^n_D(FX,F(S_1))$.

Source: derived here. -/
lemma exactFunctor_covariantSequence_map_app_zero (X : C) {S : ShortComplex C}
    (hS : S.ShortExact) (n m : ℕ) (h : n + 1 = m) :
    (exactFunctor_covariantSequence_map F X hS n m h).app 0 =
      ((exactFunctorExtBifunctorComparison F n).app (Opposite.op X)).app S.X₁ := by
  simp only [exactFunctor_covariantSequence_map, ComposableArrows.homMk₅_app_zero]

/-- **The connecting-source component is the original third Ext-group map.**
Fix abelian $C,D$ with Hom universes $v_C,v_D$ and common Ext universe $w$.
For additive exact $F:C\to D$, short exact $S$, $X:C$ and $n+1=m$,
component two is $F_*:\operatorname{Ext}^n_C(X,S_3)\to
\operatorname{Ext}^n_D(FX,F(S_3))$, the source of the actual connecting square.

Source: derived here. -/
lemma exactFunctor_covariantSequence_map_app_two (X : C) {S : ShortComplex C}
    (hS : S.ShortExact) (n m : ℕ) (h : n + 1 = m) :
    (exactFunctor_covariantSequence_map F X hS n m h).app 2 =
      ((exactFunctorExtBifunctorComparison F n).app (Opposite.op X)).app S.X₃ := by
  simp only [exactFunctor_covariantSequence_map, ComposableArrows.homMk₅_app_two]

/-- **The connecting-target component is the original next-degree Ext-group map.**
Fix abelian $C,D$ with Hom universes $v_C,v_D$ and common Ext universe $w$.
For additive exact $F:C\to D$, short exact $S$, $X:C$ and $n+1=m$,
component three is $F_*:\operatorname{Ext}^m_C(X,S_1)\to
\operatorname{Ext}^m_D(FX,F(S_1))$, retaining the original connecting target.

Source: derived here. -/
lemma exactFunctor_covariantSequence_map_app_three (X : C) {S : ShortComplex C}
    (hS : S.ShortExact) (n m : ℕ) (h : n + 1 = m) :
    (exactFunctor_covariantSequence_map F X hS n m h).app 3 =
      ((exactFunctorExtBifunctorComparison F m).app (Opposite.op X)).app S.X₁ := by
  simp only [exactFunctor_covariantSequence_map, ComposableArrows.homMk₅_app_three]

end CategoryTheory.Abelian
