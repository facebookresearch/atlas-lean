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
# Actual connecting maps and primitive lifting through natural coefficient recovery

Recovery commutes with the original covariant and signed contravariant Ext
connecting maps. If the coefficient diagram is a genuine natural retract,
an arbitrary primitive in the image category recovers an original primitive.
Thus membership in Yoneda-product and connecting ranges is reflected without
assuming surjectivity of the Ext map induced by the exact functor.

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

/-- **Recovery commutes with the original covariant connecting map on arbitrary classes.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom universe $v$ and $\mathrm{HasExt}^{w}C$.
Let additive exact $F:C\to C$ and natural $\iota:\mathrm{Id}\to F$,
$\pi:F\to\mathrm{Id}$ define $q(a)=[\iota];a;[\pi]$. For short exact $S$,
$X:C$, $n+1=m$ and arbitrary $a\in\operatorname{Ext}^n(FX,F(S_3))$,
$q_{X,S_1}^m(a;[F(S)])=q_{X,S_3}^n(a);[S]$.
Exact means preservation of finite limits and colimits.

Source: derived here. -/
lemma naturalCoefficientRecovery_covariantConnecting {S : ShortComplex C}
    (hS : S.ShortExact) {X : C} {n m : ℕ} (h : n + 1 = m)
    (a : Ext.{w} (F.obj X) (F.obj S.X₃) n) :
    naturalCoefficientRecovery F ι π X S.X₁ m
        (a.comp (hS.map_of_exact F).extClass h) =
      (naturalCoefficientRecovery F ι π X S.X₃ n a).comp hS.extClass h := by
  rw [← Ext.mapExactFunctor_extClass, naturalCoefficientRecovery_postcomp]

/-- **Recovery commutes with the signed contravariant connecting map on arbitrary classes.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom universe $v$ and $\mathrm{HasExt}^{w}C$.
For additive exact $F:C\to C$, natural $\iota,\pi$ and $q(a)=[\iota];a;[\pi]$,
let $S$ be short exact, $Y:C$, $n+1=m$ and
$a\in\operatorname{Ext}^n(F(S_1),FY)$. With the native sign $(-1)^m$,
$q_{S_3,Y}^m(\delta_{F(S)}a)=\delta_S(q_{S_1,Y}^n(a))$.

Source: derived here. -/
lemma naturalCoefficientRecovery_signedConnecting {S : ShortComplex C}
    (hS : S.ShortExact) {Y : C} {n m : ℕ} (h : n + 1 = m)
    (a : Ext.{w} (F.obj S.X₁) (F.obj Y) n) :
    naturalCoefficientRecovery F ι π S.X₃ Y m (Ext.δ (hS.map_of_exact F) n m h a) =
      Ext.δ hS n m h (naturalCoefficientRecovery F ι π S.X₁ Y n a) := by
  simp only [Ext.δ_apply, Units.smul_def]
  rw [map_zsmul, ← Ext.mapExactFunctor_extClass,
    naturalCoefficientRecovery_precomp]

/-- **The covariant recovery square is an equality of additive maps.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom universe $v$ and $\mathrm{HasExt}^{w}C$.
For additive exact $F:C\to C$, natural $\iota,\pi$, short exact $S$, $X:C$ and
$n+1=m$, the actual maps satisfy
$q^m\circ([F(S)])_*=([S])_*\circ q^n$ from
$\operatorname{Ext}^n(FX,F(S_3))$ to $\operatorname{Ext}^m(X,S_1)$.

Source: derived here. -/
lemma naturalCoefficientRecovery_covariantConnecting_addHom {S : ShortComplex C}
    (hS : S.ShortExact) (X : C) (n m : ℕ) (h : n + 1 = m) :
    (naturalCoefficientRecovery F ι π X S.X₁ m).comp
        ((hS.map_of_exact F).extClass.postcomp (F.obj X) h) =
      (hS.extClass.postcomp X h).comp (naturalCoefficientRecovery F ι π X S.X₃ n) := by
  ext a
  exact naturalCoefficientRecovery_covariantConnecting F ι π hS h a

/-- **The signed recovery square is an equality of additive maps.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom universe $v$ and $\mathrm{HasExt}^{w}C$.
For additive exact $F:C\to C$, natural $\iota,\pi$, short exact $S$, $Y:C$ and
$n+1=m$, native signed connecting maps satisfy
$q^m\circ\delta_{F(S)}=\delta_S\circ q^n$ from
$\operatorname{Ext}^n(F(S_1),FY)$ to $\operatorname{Ext}^m(S_3,Y)$.

Source: derived here. -/
lemma naturalCoefficientRecovery_signedConnecting_addHom {S : ShortComplex C}
    (hS : S.ShortExact) (Y : C) (n m : ℕ) (h : n + 1 = m) :
    (naturalCoefficientRecovery F ι π S.X₃ Y m).comp (Ext.δ (hS.map_of_exact F) n m h) =
      (Ext.δ hS n m h).comp (naturalCoefficientRecovery F ι π S.X₁ Y n) := by
  ext a
  exact naturalCoefficientRecovery_signedConnecting F ι π hS h a

/-- **A natural retract reflects membership in every original postcomposition range.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom universe $v$ and $\mathrm{HasExt}^{w}C$.
For additive exact $F:C\to C$ with natural $\iota;\pi=\mathrm{id}$, let
$\beta\in\operatorname{Ext}^m(Y,Z)$, $n+m=p$ and $e\in\operatorname{Ext}^p(X,Z)$.
Then $F_*e\in\operatorname{im}((F_*\beta)_*)\iff e\in\operatorname{im}(\beta_*)$.
The target primitive may be any class in $\operatorname{Ext}^n(FX,FY)$.

Source: derived here. -/
lemma mapExactFunctor_postcomp_range_iff_of_natural_retract
    (hret : ι ≫ π = 𝟙 (𝟭 C)) {X Y Z : C} {n m p : ℕ} (h : n + m = p)
    (β : Ext.{w} Y Z m) (e : Ext.{w} X Z p) :
    e.mapExactFunctor F ∈ Set.range ((β.mapExactFunctor F).postcomp (F.obj X) h) ↔
      e ∈ Set.range (β.postcomp X h) := by
  have h1 : ι ≫ π = (1 : ℤ) • 𝟙 (𝟭 C) := by simpa only [one_zsmul] using hret
  constructor
  · rintro ⟨a, ha⟩
    change a.comp (β.mapExactFunctor F) h = e.mapExactFunctor F at ha
    refine ⟨naturalCoefficientRecovery F ι π X Y n a, ?_⟩
    change (naturalCoefficientRecovery F ι π X Y n a).comp β h = e
    rw [← naturalCoefficientRecovery_postcomp, ha]
    simpa only [one_zsmul] using naturalCoefficientRecovery_mapExactFunctor F ι π 1 h1 e
  · rintro ⟨a, ha⟩
    change a.comp β h = e at ha
    refine ⟨a.mapExactFunctor F, ?_⟩
    change (a.mapExactFunctor F).comp (β.mapExactFunctor F) h = e.mapExactFunctor F
    rw [← Ext.mapExactFunctor_comp, ha]

/-- **A natural retract reflects membership in every original precomposition range.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom universe $v$ and $\mathrm{HasExt}^{w}C$.
For additive exact $F:C\to C$ with natural $\iota;\pi=\mathrm{id}$, let
$\alpha\in\operatorname{Ext}^k(X,Y)$, $k+n=p$ and $e\in\operatorname{Ext}^p(X,Z)$.
Then $F_*e\in\operatorname{im}((F_*\alpha)^*)\iff e\in\operatorname{im}(\alpha^*)$,
allowing arbitrary target primitives in $\operatorname{Ext}^n(FY,FZ)$.

Source: derived here. -/
lemma mapExactFunctor_precomp_range_iff_of_natural_retract
    (hret : ι ≫ π = 𝟙 (𝟭 C)) {X Y Z : C} {k n p : ℕ} (h : k + n = p)
    (α : Ext.{w} X Y k) (e : Ext.{w} X Z p) :
    e.mapExactFunctor F ∈ Set.range ((α.mapExactFunctor F).precomp (F.obj Z) h) ↔
      e ∈ Set.range (α.precomp Z h) := by
  have h1 : ι ≫ π = (1 : ℤ) • 𝟙 (𝟭 C) := by simpa only [one_zsmul] using hret
  constructor
  · rintro ⟨a, ha⟩
    change (α.mapExactFunctor F).comp a h = e.mapExactFunctor F at ha
    refine ⟨naturalCoefficientRecovery F ι π Y Z n a, ?_⟩
    change α.comp (naturalCoefficientRecovery F ι π Y Z n a) h = e
    rw [← naturalCoefficientRecovery_precomp, ha]
    simpa only [one_zsmul] using naturalCoefficientRecovery_mapExactFunctor F ι π 1 h1 e
  · rintro ⟨a, ha⟩
    change α.comp a h = e at ha
    refine ⟨a.mapExactFunctor F, ?_⟩
    change (α.mapExactFunctor F).comp (a.mapExactFunctor F) h = e.mapExactFunctor F
    rw [← Ext.mapExactFunctor_comp, ha]

/-- **A natural retract reflects the range of the original signed connecting map.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom universe $v$ and $\mathrm{HasExt}^{w}C$.
For additive exact $F:C\to C$ with natural $\iota;\pi=\mathrm{id}$, short exact $S$,
$Y:C$, $n+1=m$ and $e\in\operatorname{Ext}^m(S_3,Y)$,
$F_*e\in\operatorname{im}(\delta_{F(S)})\iff e\in\operatorname{im}(\delta_S)$.
This lifts an actual arbitrary target primitive through $q$ with the native sign.

Source: derived here. -/
lemma mapExactFunctor_signedConnecting_range_iff_of_natural_retract
    (hret : ι ≫ π = 𝟙 (𝟭 C)) {S : ShortComplex C} (hS : S.ShortExact)
    {Y : C} {n m : ℕ} (h : n + 1 = m) (e : Ext.{w} S.X₃ Y m) :
    e.mapExactFunctor F ∈ Set.range (Ext.δ (hS.map_of_exact F) n m h) ↔
      e ∈ Set.range (Ext.δ hS n m h) := by
  have h1 : ι ≫ π = (1 : ℤ) • 𝟙 (𝟭 C) := by simpa only [one_zsmul] using hret
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨naturalCoefficientRecovery F ι π S.X₁ Y n a, ?_⟩
    rw [← naturalCoefficientRecovery_signedConnecting, ha]
    simpa only [one_zsmul] using naturalCoefficientRecovery_mapExactFunctor F ι π 1 h1 e
  · rintro ⟨a, ha⟩
    refine ⟨a.mapExactFunctor F, ?_⟩
    rw [← Ext.mapExactFunctor_signedConnecting, ha]

end CategoryTheory.Abelian.Ext
