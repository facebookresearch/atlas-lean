/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# Coefficients of native signed connecting classes and actual resolution representatives

Let $C$ be abelian with independent object, morphism and Ext universes. An actual short
exact sequence $S=(A\to B\to D)$ gives the native signed connecting map
$\delta_S:\operatorname{Ext}^n_C(A,X)\to\operatorname{Ext}^{n+1}_C(D,X)$.

A target coefficient $g:X\to Y$ commutes with this same map, including its factor
$(-1)^{n+1}$. In an actual injective resolution, the native cocycle construction
of the connecting class is independent of its auxiliary extension through $B$.
The results below expose these equalities without constructing a new connecting functor.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe u v w

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- **A target coefficient commutes with the native signed connecting map.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$ and $\mathrm{HasExt}^{w}\ C$.
For short exact $S=(A\to B\to D)$, $g:X\to Y$, $n:\mathbb N$ and
$e\in\operatorname{Ext}^n_C(A,X)$, the result is
$\delta_S(e;\operatorname{Ext.mk}_0(g))=\delta_S(e);\operatorname{Ext.mk}_0(g)$.
Both sides use the native factor $(-1)^{n+1}$.

Source: derived here. -/
lemma native_signed_delta_target_naturality {S : ShortComplex C} (hS : S.ShortExact)
    {X Y : C} (g : X ⟶ Y) (n : ℕ) (e : Ext S.X₁ X n) :
    Ext.δ hS n (n + 1) rfl (e.comp (Ext.mk₀ g) (add_zero n)) =
      (Ext.δ hS n (n + 1) rfl e).comp (Ext.mk₀ g) (add_zero (n + 1)) := by
  have hassoc := Ext.comp_assoc_of_third_deg_zero hS.extClass e (Ext.mk₀ g)
    (show 1 + n = n + 1 by omega)
  obtain h | h := Int.units_eq_one_or (Int.negOnePow (n + 1))
  · simpa only [Ext.δ_apply, h, Units.smul_def, one_smul] using hassoc.symm
  · simpa only [Ext.δ_apply, h, Units.smul_def, neg_one_smul, Ext.neg_comp] using
      congrArg Neg.neg hassoc.symm

/-- **Two actual connecting cocycle constructions give the same native Ext class.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$ and $\mathrm{HasExt}^{w}\ C$.
For short exact $S=(A\xrightarrow{i}B\xrightarrow{p}D)$, $X:C$, $n:\mathbb N$ and
$I:\mathrm{InjectiveResolution}\ X$, let $a:A\to I^n$ have two extensions $b,b':B\to I^n$.
If $p;c=b;d_I$ and $p;c'=b';d_I$, the cocycles $c,c':D\to I^{n+1}$ give the same class
in $\operatorname{Ext}^{n+1}_C(D,X)$, since both are the native signed $\delta_S([a])$.

Source: derived here. -/
lemma native_signed_delta_resolution_construction_independent {S : ShortComplex C}
    (hS : S.ShortExact) {X : C} (I : InjectiveResolution X) (n : ℕ)
    (a : S.X₁ ⟶ I.cocomplex.X n)
    (b b' : S.X₂ ⟶ I.cocomplex.X n) (hb : S.f ≫ b = a) (hb' : S.f ≫ b' = a)
    (c c' : S.X₃ ⟶ I.cocomplex.X (n + 1))
    (hc : S.g ≫ c = b ≫ I.cocomplex.d n (n + 1))
    (hc' : S.g ≫ c' = b' ≫ I.cocomplex.d n (n + 1))
    (hcz : c ≫ I.cocomplex.d (n + 1) (n + 2) = 0)
    (hc'z : c' ≫ I.cocomplex.d (n + 1) (n + 2) = 0) :
    I.extMk c (n + 2) rfl hcz = I.extMk c' (n + 2) rfl hc'z := by
  have ha : a ≫ I.cocomplex.d n (n + 1) = 0 := by
    rw [← hb, Category.assoc, ← hc, ← Category.assoc, S.zero, zero_comp]
  have h := I.δ_extMk hS a (n + 1) rfl b hb c hc (n + 2) rfl
  have h' := I.δ_extMk hS a (n + 1) rfl b' hb' c' hc' (n + 2) rfl
  exact h.symm.trans h'


/-- **Actual resolution coefficient maps preserve the native connecting representative.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$ and $\mathrm{HasExt}^{w}\ C$.
For short exact $S=(A\xrightarrow{i}B\xrightarrow{p}D)$, $g:X\to Y$, $n:\mathbb N$,
resolutions $I,J$ of $X,Y$ and a lift $\phi:I\to J$ of $g$, take
$a:A\to I^n$, $b:B\to I^n$, $c:D\to I^{n+1}$ with $i;b=a$ and $p;c=b;d_I$.
The native connecting class after the target coefficient $g$ is represented in $J$
by $c;\phi^{n+1}$. The original sign and the same actual resolution lift are retained.

Source: derived here. -/
lemma native_signed_delta_resolution_coefficient {S : ShortComplex C}
    (hS : S.ShortExact) {X Y : C} (g : X ⟶ Y)
    (I : InjectiveResolution X) (J : InjectiveResolution Y) (n : ℕ)
    (φ : InjectiveResolution.Hom I J g)
    (a : S.X₁ ⟶ I.cocomplex.X n)
    (b : S.X₂ ⟶ I.cocomplex.X n) (hb : S.f ≫ b = a)
    (c : S.X₃ ⟶ I.cocomplex.X (n + 1))
    (hc : S.g ≫ c = b ≫ I.cocomplex.d n (n + 1))
    (ha : a ≫ I.cocomplex.d n (n + 1) = 0)
    (hcz : c ≫ I.cocomplex.d (n + 1) (n + 2) = 0) :
    Ext.δ hS n (n + 1) rfl
        ((I.extMk a (n + 1) rfl ha).comp (Ext.mk₀ g) (add_zero n)) =
      J.extMk (c ≫ φ.hom.f (n + 1)) (n + 2) rfl (by
        rw [Category.assoc, φ.hom.comm (n + 1) (n + 2), ← Category.assoc,
          hcz, zero_comp]) := by
  calc
    _ = (Ext.δ hS n (n + 1) rfl (I.extMk a (n + 1) rfl ha)).comp
        (Ext.mk₀ g) (add_zero (n + 1)) :=
      native_signed_delta_target_naturality hS g n _
    _ = (I.extMk c (n + 2) rfl hcz).comp (Ext.mk₀ g) (add_zero (n + 1)) := by
      rw [I.δ_extMk hS a (n + 1) rfl b hb c hc (n + 2) rfl]
    _ = _ := I.extMk_comp_mk₀ c (n + 2) rfl hcz φ


/-- **An actual target coefficient preserves the obstruction to lifting through the mono.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$ and $\mathrm{HasExt}^{w}\ C$.
For short exact $S=(A\xrightarrow{i}B\xrightarrow{p}D)$, $g:X\to Y$, $n:\mathbb N$
and $e\in\operatorname{Ext}^n_C(A,X)$, if its native signed connecting image is zero,
then the coefficient image $e;\operatorname{Ext.mk}_0(g)$ also has zero connecting image.
This statement assumes no exactness of a separate coefficient functor or model choice.

Source: derived here. -/
lemma native_signed_delta_zero_preserved_by_target {S : ShortComplex C}
    (hS : S.ShortExact) {X Y : C} (g : X ⟶ Y) (n : ℕ)
    (e : Ext S.X₁ X n) (he : Ext.δ hS n (n + 1) rfl e = 0) :
    Ext.δ hS n (n + 1) rfl (e.comp (Ext.mk₀ g) (add_zero n)) = 0 := by
  rw [native_signed_delta_target_naturality hS g n e, he, Ext.zero_comp]

/-- **An injective target coefficient reflects a native connecting obstruction.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$ and $\mathrm{HasExt}^{w}\ C$.
For short exact $S=(A\xrightarrow{i}B\xrightarrow{p}D)$, $g:X\to Y$, $n:\mathbb N$
and $e\in\operatorname{Ext}^n_C(A,X)$, suppose the actual coefficient map
$\operatorname{Ext}^{n+1}(D,g)$ is mono. Then its coefficient image has zero native
connecting class iff $e$ does. The mono hypothesis is on that exact Ext map.

Source: derived here. -/
lemma native_signed_delta_zero_iff_target_of_mono {S : ShortComplex C}
    (hS : S.ShortExact) {X Y : C} (g : X ⟶ Y) (n : ℕ)
    [Mono ((extFunctorObj S.X₃ (n + 1)).map g)] (e : Ext S.X₁ X n) :
    Ext.δ hS n (n + 1) rfl (e.comp (Ext.mk₀ g) (add_zero n)) = 0 ↔
      Ext.δ hS n (n + 1) rfl e = 0 := by
  rw [native_signed_delta_target_naturality hS g n e]
  let q := (extFunctorObj S.X₃ (n + 1)).map g
  change q (Ext.δ hS n (n + 1) rfl e) = 0 ↔ Ext.δ hS n (n + 1) rfl e = 0
  have hq := (AddCommGrpCat.mono_iff_injective q).1 inferInstance
  constructor
  · intro h
    apply hq
    simpa only [map_zero] using h
  · intro h
    rw [h, map_zero]

end CategoryTheory.Abelian
