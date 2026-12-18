/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Ext recovery from actual natural coefficient diagrams

For an endofunctor $F$ and natural maps $\iota:\mathrm{Id}\to F$,
$\pi:F\to\mathrm{Id}$, precomposition by $\iota_X$ and postcomposition by
$\pi_Y$ give an additive map from $\operatorname{Ext}^n(FX,FY)$ to
$\operatorname{Ext}^n(X,Y)$. If $F$ is exact and $\iota;\pi=d\,\mathrm{id}$,
the recovery of the native image of a class is its integer multiple by $d$.
In particular, a genuine natural retract detects Ext classes and Yoneda products
in every degree without projective- or injective-preservation hypotheses.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext

universe u v w

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- **The actual natural coefficient maps define an additive Ext recovery.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom universe $v$ and $\mathrm{HasExt}^{w}C$.
For $F:C\to C$, natural $\iota:\mathrm{Id}\to F$, $\pi:F\to\mathrm{Id}$,
$X,Y:C$ and $n\in\mathbb N$, define
$q_{X,Y}^n(a)=[\iota_X];a;[\pi_Y]$ from
$\operatorname{Ext}^n(FX,FY)$ to $\operatorname{Ext}^n(X,Y)$.
The degree-zero brackets are native $\operatorname{Ext.mk}_0$ classes.

Source: derived here. -/
def naturalCoefficientRecovery (F : C ⥤ C) (ι : 𝟭 C ⟶ F) (π : F ⟶ 𝟭 C)
    (X Y : C) (n : ℕ) : Ext.{w} (F.obj X) (F.obj Y) n →+ Ext.{w} X Y n :=
  ((Ext.mk₀ (π.app Y)).postcomp X (add_zero n)).comp
    ((Ext.mk₀ (ι.app X)).precomp (F.obj Y) (zero_add n))

/-- **Recovery is exactly precomposition and postcomposition by the supplied maps.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom universe $v$ and $\mathrm{HasExt}^{w}C$.
For $F:C\to C$, natural $\iota:\mathrm{Id}\to F$, $\pi:F\to\mathrm{Id}$,
$X,Y:C$, $n\in\mathbb N$ and $a\in\operatorname{Ext}^n(FX,FY)$,
$q_{X,Y}^n(a)=([\iota_X];a);[\pi_Y]$ with the original native Yoneda composition.

Source: derived here. -/
lemma naturalCoefficientRecovery_apply (F : C ⥤ C) (ι : 𝟭 C ⟶ F) (π : F ⟶ 𝟭 C)
    {X Y : C} {n : ℕ} (a : Ext.{w} (F.obj X) (F.obj Y) n) :
    naturalCoefficientRecovery F ι π X Y n a =
      ((Ext.mk₀ (ι.app X)).comp a (zero_add n)).comp
        (Ext.mk₀ (π.app Y)) (add_zero n) := rfl

/-- **A scalar-weighted natural retract recovers the same scalar on every Ext degree.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom universe $v$ and $\mathrm{HasExt}^{w}C$.
Let additive $F:C\to C$ preserve finite limits and colimits, and let natural
$\iota:\mathrm{Id}\to F$, $\pi:F\to\mathrm{Id}$ satisfy
$\iota;\pi=d\,\mathrm{id}_{\mathrm{Id}}$ for $d\in\mathbb Z$.
For $e\in\operatorname{Ext}^n(X,Y)$, the native map satisfies $q^n(F_*e)=d\cdot e$.

Source: derived here. -/
lemma naturalCoefficientRecovery_mapExactFunctor (F : C ⥤ C) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (ι : 𝟭 C ⟶ F) (π : F ⟶ 𝟭 C) (d : ℤ) (h : ι ≫ π = d • 𝟙 (𝟭 C))
    {X Y : C} {n : ℕ} (e : Ext.{w} X Y n) :
    naturalCoefficientRecovery F ι π X Y n (e.mapExactFunctor F) = d • e := by
  have hi := Ext.mapExactFunctor_comp_mk₀_natTransApp e ι
  rw [Ext.id_mapExactFunctor] at hi
  have hY : ι.app Y ≫ π.app Y = d • 𝟙 Y := by
    simpa only [NatTrans.comp_app, NatTrans.id_app, NatTrans.app_zsmul] using
      congrArg (fun q => q.app Y) h
  rw [naturalCoefficientRecovery_apply, ← hi, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, hY]
  exact (Ext.smul_eq_comp_mk₀ (R := ℤ) e d).symm

/-- **The kernel of an exact-functor Ext map is annihilated by the coefficient degree.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom universe $v$ and $\mathrm{HasExt}^{w}C$.
For additive exact $F:C\to C$ and natural $\iota,\pi$ with
$\iota;\pi=d\,\mathrm{id}$, every $e\in\operatorname{Ext}^n(X,Y)$ with $F_*e=0$
satisfies $d\cdot e=0$. Exact means preservation of finite limits and colimits.

Source: derived here. -/
lemma mapExactFunctor_kernel_annihilated_of_natural_coefficients (F : C ⥤ C)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (ι : 𝟭 C ⟶ F) (π : F ⟶ 𝟭 C) (d : ℤ) (h : ι ≫ π = d • 𝟙 (𝟭 C))
    {X Y : C} {n : ℕ} (e : Ext.{w} X Y n) (he : e.mapExactFunctor F = 0) :
    d • e = 0 := by
  rw [← naturalCoefficientRecovery_mapExactFunctor F ι π d h e, he, map_zero]

/-- **An actual natural retract makes the native exact-functor Ext map injective.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom universe $v$ and $\mathrm{HasExt}^{w}C$.
Let additive $F:C\to C$ preserve finite limits and colimits and admit natural
$\iota:\mathrm{Id}\to F$, $\pi:F\to\mathrm{Id}$ with $\iota;\pi=\mathrm{id}$.
Then $F_*:\operatorname{Ext}^n(X,Y)\to\operatorname{Ext}^n(FX,FY)$ is injective
for all $X,Y:C$ and all $n\in\mathbb N$.

Source: derived here. -/
lemma mapExtAddHom_injective_of_natural_retract (F : C ⥤ C) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (ι : 𝟭 C ⟶ F) (π : F ⟶ 𝟭 C) (h : ι ≫ π = 𝟙 (𝟭 C)) (X Y : C) (n : ℕ) :
    Function.Injective (F.mapExtAddHom X Y n) := by
  have h1 : ι ≫ π = (1 : ℤ) • 𝟙 (𝟭 C) := by simpa only [one_zsmul] using h
  intro e e' he
  have hr := congrArg (naturalCoefficientRecovery F ι π X Y n) he
  simpa only [Functor.mapExtAddHom_apply,
    naturalCoefficientRecovery_mapExactFunctor F ι π 1 h1, one_zsmul] using hr

/-- **A natural retract detects zero Ext classes after the actual exact-functor map.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom universe $v$ and $\mathrm{HasExt}^{w}C$.
For additive exact $F:C\to C$ with natural $\iota;\pi=\mathrm{id}$,
$F_*e=0\iff e=0$ for $e\in\operatorname{Ext}^n(X,Y)$.
The inverse implication uses the native additive Ext map.

Source: derived here. -/
lemma mapExactFunctor_eq_zero_iff_of_natural_retract (F : C ⥤ C) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (ι : 𝟭 C ⟶ F) (π : F ⟶ 𝟭 C) (h : ι ≫ π = 𝟙 (𝟭 C))
    {X Y : C} {n : ℕ} (e : Ext.{w} X Y n) :
    e.mapExactFunctor F = 0 ↔ e = 0 := by
  constructor
  · intro he
    apply mapExtAddHom_injective_of_natural_retract F ι π h X Y n
    simpa only [Functor.mapExtAddHom_apply, map_zero] using he
  · rintro rfl
    exact Ext.mapExactFunctor_zero F X Y n

/-- **A natural retract reflects annihilation by every integer coefficient.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom universe $v$ and $\mathrm{HasExt}^{w}C$.
For additive exact $F:C\to C$ and natural $\iota;\pi=\mathrm{id}$,
$d\cdot F_*e=0\iff d\cdot e=0$ for $d\in\mathbb Z$ and
$e\in\operatorname{Ext}^n(X,Y)$.

Source: derived here. -/
lemma mapExactFunctor_zsmul_zero_iff_of_natural_retract (F : C ⥤ C) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (ι : 𝟭 C ⟶ F) (π : F ⟶ 𝟭 C) (h : ι ≫ π = 𝟙 (𝟭 C))
    {X Y : C} {n : ℕ} (d : ℤ) (e : Ext.{w} X Y n) :
    d • e.mapExactFunctor F = 0 ↔ d • e = 0 := by
  have hzero := mapExactFunctor_eq_zero_iff_of_natural_retract F ι π h (d • e)
  simpa only [← Functor.mapExtAddHom_apply, map_zsmul] using hzero

/-- **A natural retract reflects vanishing of the actual Yoneda product.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom universe $v$ and $\mathrm{HasExt}^{w}C$.
For additive exact $F:C\to C$ with natural $\iota;\pi=\mathrm{id}$,
$\alpha\in\operatorname{Ext}^a(X,Y)$, $\beta\in\operatorname{Ext}^b(Y,Z)$ and $a+b=c$,
one has $F_*\alpha;F_*\beta=0\iff\alpha;\beta=0$ in the native degree-$c$ groups.

Source: derived here. -/
lemma mapExactFunctor_product_zero_iff_of_natural_retract (F : C ⥤ C) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (ι : 𝟭 C ⟶ F) (π : F ⟶ 𝟭 C) (h : ι ≫ π = 𝟙 (𝟭 C))
    {X Y Z : C} {a b c : ℕ} (hc : a + b = c)
    (α : Ext.{w} X Y a) (β : Ext.{w} Y Z b) :
    (α.mapExactFunctor F).comp (β.mapExactFunctor F) hc = 0 ↔ α.comp β hc = 0 := by
  rw [← Ext.mapExactFunctor_comp]
  exact mapExactFunctor_eq_zero_iff_of_natural_retract F ι π h (α.comp β hc)

end CategoryTheory.Abelian.Ext
