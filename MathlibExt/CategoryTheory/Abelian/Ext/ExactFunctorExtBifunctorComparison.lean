/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# The native exact-functor Ext maps form a comparison of bifunctors

For an exact functor $F:C\to D$, the existing additive maps on Ext are natural
in the original source and target. They therefore form a natural transformation
from the native Ext bifunctor of $C$ to that of $D$ restricted along $F$ in both
variables. Its degree-zero, Yoneda-product and extension-class characteristics
are the corresponding native map laws.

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

/-- **An exact functor gives the actual natural comparison of native Ext bifunctors.**
Fix abelian $C:\mathrm{Type}\,u_C$ and $D:\mathrm{Type}\,u_D$ with independent Hom
universes $v_C,v_D$ and a common Ext universe $w$. Let additive $F:C\to D$
preserve finite limits and colimits. In degree $n$, the component at $X,Y:C$
is the native additive map $F_*:\operatorname{Ext}^n_C(X,Y)\to
\operatorname{Ext}^n_D(FX,FY)$, natural contravariantly in $X$ and covariantly in $Y$.

Source: derived here. -/
def exactFunctorExtBifunctorComparison (n : ℕ) :
    extFunctor (C := C) n ⟶ F.op ⋙ extFunctor (C := D) n ⋙
      (Functor.whiskeringLeft C D AddCommGrpCat.{w}).obj F where
  app X :=
    { app Y := AddCommGrpCat.ofHom (F.mapExtAddHom X.unop Y n)
      naturality := by
        intro Y Y' f
        apply AddCommGrpCat.hom_ext
        ext e : 1
        change (e.comp (Ext.mk₀ f) (add_zero n)).mapExactFunctor F =
          (e.mapExactFunctor F).comp (Ext.mk₀ (F.map f)) (add_zero n)
        rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀] }
  naturality := by
    intro X X' f
    apply NatTrans.ext
    intro Y
    apply AddCommGrpCat.hom_ext
    ext e : 1
    change ((Ext.mk₀ f.unop).comp e (zero_add n)).mapExactFunctor F =
      (Ext.mk₀ (F.map f.unop)).comp (e.mapExactFunctor F) (zero_add n)
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]

/-- **The bifunctor comparison uses exactly the original native additive Ext map.**
Fix abelian $C,D$ with Hom universes $v_C,v_D$ and common Ext universe $w$.
For additive exact $F:C\to D$, $X,Y:C$, $n\in\mathbb N$ and
$e\in\operatorname{Ext}^n_C(X,Y)$, the comparison component is $F_*e$.
Exact means preservation of finite limits and colimits.

Source: derived here. -/
lemma exactFunctorExtBifunctorComparison_apply {X Y : C} {n : ℕ}
    (e : Ext.{w} X Y n) :
    ((exactFunctorExtBifunctorComparison F n).app (Opposite.op X)).app Y e =
      e.mapExactFunctor F := rfl

/-- **The degree-zero bifunctor comparison maps the original Hom class.**
Fix abelian $C,D$ with Hom universes $v_C,v_D$ and common Ext universe $w$.
For additive exact $F:C\to D$ and $f:X\to Y$ in $C$, the degree-zero comparison
sends $\operatorname{Ext.mk}_0(f)$ to $\operatorname{Ext.mk}_0(F(f))$.

Source: derived here. -/
lemma exactFunctorExtBifunctorComparison_mk₀ {X Y : C} (f : X ⟶ Y) :
    ((exactFunctorExtBifunctorComparison F 0).app (Opposite.op X)).app Y (Ext.mk₀ f) =
      Ext.mk₀ (F.map f) := Ext.mapExactFunctor_mk₀ F f

/-- **The graded bifunctor comparison respects original Yoneda products.**
Fix abelian $C,D$ with Hom universes $v_C,v_D$ and common Ext universe $w$.
For additive exact $F:C\to D$, $\alpha\in\operatorname{Ext}^a_C(X,Y)$,
$\beta\in\operatorname{Ext}^b_C(Y,Z)$ and $a+b=c$, its components satisfy
$F_*(\alpha;\beta)=F_*\alpha;F_*\beta$ in $\operatorname{Ext}^c_D(FX,FZ)$.

Source: derived here. -/
lemma exactFunctorExtBifunctorComparison_product {X Y Z : C} {a b c : ℕ}
    (h : a + b = c) (α : Ext.{w} X Y a) (β : Ext.{w} Y Z b) :
    ((exactFunctorExtBifunctorComparison F c).app (Opposite.op X)).app Z (α.comp β h) =
      (((exactFunctorExtBifunctorComparison F a).app (Opposite.op X)).app Y α).comp
        (((exactFunctorExtBifunctorComparison F b).app (Opposite.op Y)).app Z β) h :=
  Ext.mapExactFunctor_comp F α β h

/-- **The bifunctor comparison carries a short exact sequence to its actual image class.**
Fix abelian $C,D$ with Hom universes $v_C,v_D$ and common Ext universe $w$.
For additive exact $F:C\to D$ and short exact $S$ in $C$, the degree-one
comparison sends $[S]$ to the class $[F(S)]$ of its actual image sequence.

Source: derived here. -/
lemma exactFunctorExtBifunctorComparison_extClass {S : ShortComplex C}
    (hS : S.ShortExact) :
    ((exactFunctorExtBifunctorComparison F 1).app (Opposite.op S.X₃)).app S.X₁ hS.extClass =
      (hS.map_of_exact F).extClass := Ext.mapExactFunctor_extClass F hS

end CategoryTheory.Abelian
