/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.NaturalCoefficientRecovery

/-!
# Naturality of actual Ext recovery with respect to Yoneda products

The recovery defined by natural coefficient maps commutes with precomposition
and postcomposition by any original Ext class transported through the exact
functor. The recovered class need not itself be in the functor's image.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  (F : C ⥤ C) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (ι : 𝟭 C ⟶ F) (π : F ⟶ 𝟭 C)

/-- **Recovery commutes with postcomposition by the image of an original Ext class.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom universe $v$ and $\mathrm{HasExt}^{w}C$.
Let additive $F:C\to C$ preserve finite limits and colimits, with natural
$\iota:\mathrm{Id}\to F$, $\pi:F\to\mathrm{Id}$ and recovery
$q(a)=[\iota];a;[\pi]$. For $a\in\operatorname{Ext}^n(FX,FY)$,
$\beta\in\operatorname{Ext}^m(Y,Z)$ and $n+m=p$,
$q_{X,Z}^p(a;F_*\beta)=q_{X,Y}^n(a);\beta$.
There is no assumption that $a$ comes from an original class.

Source: derived here. -/
lemma naturalCoefficientRecovery_postcomp {X Y Z : C} {n m p : ℕ}
    (h : n + m = p) (a : Ext.{w} (F.obj X) (F.obj Y) n) (β : Ext.{w} Y Z m) :
    naturalCoefficientRecovery F ι π X Z p (a.comp (β.mapExactFunctor F) h) =
      (naturalCoefficientRecovery F ι π X Y n a).comp β h := by
  have hp := Ext.mapExactFunctor_comp_mk₀_natTransApp β π
  rw [Ext.id_mapExactFunctor] at hp
  simp only [naturalCoefficientRecovery_apply]
  rw [← Ext.comp_assoc (Ext.mk₀ (ι.app X)) a (β.mapExactFunctor F)
      (zero_add n) h (by simpa only [zero_add] using h),
    Ext.comp_assoc_of_third_deg_zero, hp, ← Ext.comp_assoc_of_second_deg_zero]

/-- **Recovery commutes with precomposition by the image of an original Ext class.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom universe $v$ and $\mathrm{HasExt}^{w}C$.
Let additive exact $F:C\to C$ and natural $\iota:\mathrm{Id}\to F$,
$\pi:F\to\mathrm{Id}$ define $q(a)=[\iota];a;[\pi]$.
For $\alpha\in\operatorname{Ext}^k(X',X)$, $a\in\operatorname{Ext}^n(FX,FY)$
and $k+n=p$, one has $q_{X',Y}^p(F_*\alpha;a)=\alpha;q_{X,Y}^n(a)$.
Exact means preservation of finite limits and colimits.

Source: derived here. -/
lemma naturalCoefficientRecovery_precomp {X' X Y : C} {k n p : ℕ}
    (h : k + n = p) (α : Ext.{w} X' X k) (a : Ext.{w} (F.obj X) (F.obj Y) n) :
    naturalCoefficientRecovery F ι π X' Y p ((α.mapExactFunctor F).comp a h) =
      α.comp (naturalCoefficientRecovery F ι π X Y n a) h := by
  have hi := Ext.mapExactFunctor_comp_mk₀_natTransApp α ι
  rw [Ext.id_mapExactFunctor] at hi
  simp only [naturalCoefficientRecovery_apply]
  rw [← Ext.comp_assoc (Ext.mk₀ (ι.app X')) (α.mapExactFunctor F) a
      (zero_add k) h (by simpa only [zero_add] using h),
    ← hi, Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero]

/-- **Recovery intertwines an original two-sided Yoneda action.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom universe $v$ and $\mathrm{HasExt}^{w}C$.
For additive exact $F:C\to C$, natural $\iota,\pi$, original
$\alpha\in\operatorname{Ext}^k(X',X)$ and $\beta\in\operatorname{Ext}^m(Y,Z)$,
and arbitrary $a\in\operatorname{Ext}^n(FX,FY)$, let $k+n=r$ and $r+m=p$.
Then $q^p((F_*\alpha;a);F_*\beta)=(\alpha;q^n(a));\beta$.

Source: derived here. -/
lemma naturalCoefficientRecovery_bivariable {X' X Y Z : C} {k n r m p : ℕ}
    (h₁ : k + n = r) (h₂ : r + m = p) (α : Ext.{w} X' X k)
    (a : Ext.{w} (F.obj X) (F.obj Y) n) (β : Ext.{w} Y Z m) :
    naturalCoefficientRecovery F ι π X' Z p
        (((α.mapExactFunctor F).comp a h₁).comp (β.mapExactFunctor F) h₂) =
      (α.comp (naturalCoefficientRecovery F ι π X Y n a) h₁).comp β h₂ := by
  rw [naturalCoefficientRecovery_postcomp, naturalCoefficientRecovery_precomp]

end CategoryTheory.Abelian.Ext
