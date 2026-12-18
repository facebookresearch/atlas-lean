/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.NaturalCoefficientRecoveryProducts
public import MathlibExt.CategoryTheory.Abelian.Ext.ExactFunctorConnectingSquares

/-!
# Ext recovery through two exact functors with independent category universes

For exact $F:C\to D$, $G:D\to C$ and actual natural coefficient maps
$\mathrm{Id}_C\to F;G\to\mathrm{Id}_C$, first use the native Ext map of $G$,
then recover through the composite. The actual coefficient degree controls
the kernel of the Ext map of $F$. A natural retract makes that map injective,
and recovery also commutes with the original covariant connecting map.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext

universe uC vC uD vD wC wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasExt.{wD} D]
  (F : C ⥤ D) (G : D ⥤ C) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (ι : 𝟭 C ⟶ F ⋙ G) (π : F ⋙ G ⟶ 𝟭 C)

/-- **Two actual exact functors and their coefficient maps define an Ext recovery.**
Fix abelian $C:\mathrm{Type}\,u_C$ and $D:\mathrm{Type}\,u_D$ with Hom universes
$v_C,v_D$ and Ext universes $w_C,w_D$. Let additive $F:C\to D$, $G:D\to C$
preserve finite limits and colimits, with natural
$\iota:\mathrm{Id}_C\to F;G$, $\pi:F;G\to\mathrm{Id}_C$.
For $X,Y:C$ and $n\in\mathbb N$, define
$q^n(a)=[\iota_X];G_*a;[\pi_Y]$ from $\operatorname{Ext}^n_D(FX,FY)$ to
$\operatorname{Ext}^n_C(X,Y)$.

Source: derived here. -/
def roundtripCoefficientRecovery (X Y : C) (n : ℕ) :
    Ext.{wD} (F.obj X) (F.obj Y) n →+ Ext.{wC} X Y n :=
  (naturalCoefficientRecovery (F ⋙ G) ι π X Y n).comp
    (G.mapExtAddHom (F.obj X) (F.obj Y) n)

/-- **Roundtrip recovery uses the original native Ext map of the second functor.**
Fix abelian $C,D$ with Hom universes $v_C,v_D$, Ext universes $w_C,w_D$,
additive exact $F:C\to D$, $G:D\to C$ and natural
$\iota:\mathrm{Id}_C\to F;G$, $\pi:F;G\to\mathrm{Id}_C$.
For $a\in\operatorname{Ext}^n_D(FX,FY)$, roundtrip recovery is
$q^n(a)=q_{F;G}^n(G_*a)$, where the latter recovery is precomposition by
$[\iota_X]$ and postcomposition by $[\pi_Y]$.

Source: derived here. -/
lemma roundtripCoefficientRecovery_apply {X Y : C} {n : ℕ}
    (a : Ext.{wD} (F.obj X) (F.obj Y) n) :
    roundtripCoefficientRecovery F G ι π X Y n a =
      naturalCoefficientRecovery (F ⋙ G) ι π X Y n (a.mapExactFunctor G) := rfl

/-- **An actual coefficient degree is recovered on every image Ext class.**
Fix abelian $C,D$ with Hom universes $v_C,v_D$, Ext universes $w_C,w_D$ and
additive exact $F:C\to D$, $G:D\to C$. Suppose actual natural maps
$\iota:\mathrm{Id}_C\to F;G$, $\pi:F;G\to\mathrm{Id}_C$ satisfy
$\iota;\pi=d\,\mathrm{id}$ for $d\in\mathbb Z$.
For $e\in\operatorname{Ext}^n_C(X,Y)$, one has $q^n(F_*e)=d\cdot e$.

Source: derived here. -/
lemma roundtripCoefficientRecovery_mapExactFunctor (d : ℤ)
    (h : ι ≫ π = d • 𝟙 (𝟭 C)) {X Y : C} {n : ℕ} (e : Ext.{wC} X Y n) :
    roundtripCoefficientRecovery F G ι π X Y n (e.mapExactFunctor F) = d • e := by
  rw [roundtripCoefficientRecovery_apply, ← Ext.comp_mapExactFunctor]
  exact naturalCoefficientRecovery_mapExactFunctor (F ⋙ G) ι π d h e

/-- **The kernel of the first functor's Ext map is killed by the actual coefficient degree.**
Fix abelian $C,D$ with Hom universes $v_C,v_D$, Ext universes $w_C,w_D$,
additive exact $F:C\to D$, $G:D\to C$ and natural $\iota;\pi=d\,\mathrm{id}$.
If $e\in\operatorname{Ext}^n_C(X,Y)$ satisfies $F_*e=0$, then $d\cdot e=0$.
No fullness or injective/projective preservation is assumed.

Source: derived here. -/
lemma mapExactFunctor_kernel_annihilated_of_roundtrip_coefficients (d : ℤ)
    (h : ι ≫ π = d • 𝟙 (𝟭 C)) {X Y : C} {n : ℕ}
    (e : Ext.{wC} X Y n) (he : e.mapExactFunctor F = 0) : d • e = 0 := by
  rw [← roundtripCoefficientRecovery_mapExactFunctor F G ι π d h e, he, map_zero]

/-- **A genuine natural roundtrip retract makes the first functor's Ext map injective.**
Fix abelian $C,D$ with independent Hom universes $v_C,v_D$ and Ext universes
$w_C,w_D$. For additive exact $F:C\to D$, $G:D\to C$ and actual natural
$\iota:\mathrm{Id}_C\to F;G$, $\pi:F;G\to\mathrm{Id}_C$ with
$\iota;\pi=\mathrm{id}$, the native $F_*$ is injective in every Ext degree.

Source: derived here. -/
lemma mapExtAddHom_injective_of_natural_roundtrip
    (h : ι ≫ π = 𝟙 (𝟭 C)) (X Y : C) (n : ℕ) :
    Function.Injective (F.mapExtAddHom X Y n) := by
  have h1 : ι ≫ π = (1 : ℤ) • 𝟙 (𝟭 C) := by simpa only [one_zsmul] using h
  intro e e' he
  have hr := congrArg (roundtripCoefficientRecovery F G ι π X Y n) he
  simpa only [Functor.mapExtAddHom_apply,
    roundtripCoefficientRecovery_mapExactFunctor F G ι π 1 h1, one_zsmul] using hr

/-- **A natural roundtrip retract detects zero Ext classes in independent category worlds.**
Fix abelian $C,D$ with Hom universes $v_C,v_D$, Ext universes $w_C,w_D$,
additive exact $F:C\to D$, $G:D\to C$ and actual natural $\iota;\pi=\mathrm{id}$.
For $e\in\operatorname{Ext}^n_C(X,Y)$, the actual maps satisfy $F_*e=0\iff e=0$.

Source: derived here. -/
lemma mapExactFunctor_eq_zero_iff_of_natural_roundtrip
    (h : ι ≫ π = 𝟙 (𝟭 C)) {X Y : C} {n : ℕ} (e : Ext.{wC} X Y n) :
    (e.mapExactFunctor F : Ext.{wD} (F.obj X) (F.obj Y) n) = 0 ↔ e = 0 := by
  constructor
  · intro he
    apply mapExtAddHom_injective_of_natural_roundtrip F G ι π h X Y n
    simpa only [Functor.mapExtAddHom_apply, map_zero] using he
  · rintro rfl
    exact Ext.mapExactFunctor_zero F X Y n

/-- **Roundtrip recovery commutes with the original covariant connecting map.**
Fix abelian $C,D$ with Hom universes $v_C,v_D$, Ext universes $w_C,w_D$,
additive exact $F:C\to D$, $G:D\to C$ and actual natural $\iota,\pi$.
For short exact $S$ in $C$, $X:C$, $n+1=m$ and arbitrary
$a\in\operatorname{Ext}^n_D(FX,F(S_3))$, one has
$q^m(a;[F(S)])=q^n(a);[S]$ in $\operatorname{Ext}^m_C(X,S_1)$.

Source: derived here. -/
lemma roundtripCoefficientRecovery_covariantConnecting {S : ShortComplex C}
    (hS : S.ShortExact) {X : C} {n m : ℕ} (h : n + 1 = m)
    (a : Ext.{wD} (F.obj X) (F.obj S.X₃) n) :
    roundtripCoefficientRecovery F G ι π X S.X₁ m
        (a.comp (hS.map_of_exact F).extClass h) =
      (roundtripCoefficientRecovery F G ι π X S.X₃ n a).comp hS.extClass h := by
  have hs : ((hS.map_of_exact F).extClass.mapExactFunctor G :
      Ext.{wC} ((F ⋙ G).obj S.X₃) ((F ⋙ G).obj S.X₁) 1) =
      hS.extClass.mapExactFunctor (F ⋙ G) := by
    rw [← Ext.mapExactFunctor_extClass, ← Ext.comp_mapExactFunctor]
  rw [roundtripCoefficientRecovery_apply, roundtripCoefficientRecovery_apply,
    Ext.mapExactFunctor_comp, hs]
  exact naturalCoefficientRecovery_postcomp (F ⋙ G) ι π h (a.mapExactFunctor G) hS.extClass

end CategoryTheory.Abelian.Ext
