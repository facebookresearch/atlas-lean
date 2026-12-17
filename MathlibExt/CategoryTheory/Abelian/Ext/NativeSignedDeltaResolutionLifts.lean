/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Native signed connecting maps and actual resolution lifts

Let $C$ be abelian with independent object, morphism and Ext universes, and let
$S=(A\xrightarrow{i}B\xrightarrow{p}D)$ be an actual short exact sequence. The native
contravariant connecting map is $\delta(e)=(-1)^{n+1}[S];e$.

For an actual injective resolution $I$ of $X$, the condition $\delta(e)=0$ is equivalent
to representing $e$ by a cocycle $b:B\to I^n$ precomposed with $i$. The connecting map
and its sign are unchanged, and the lift is into the original resolution terms.
No derived-object vanishing, embedding comparison or expected isomorphism is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

universe u v w

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- **An incoming original Ext coefficient has zero native signed connecting image.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$ and $\mathrm{HasExt}^{w}\ C$.
For $S=(A\xrightarrow{i}B\xrightarrow{p}D)$ short exact, $X:C$, $n:\mathbb N$ and
$e\in\operatorname{Ext}^n_C(B,X)$, the native map
$\delta:\operatorname{Ext}^n_C(A,X)\to\operatorname{Ext}^{n+1}_C(D,X)$ satisfies
$\delta(\operatorname{Ext.mk}_0(i);e)=0$. Its factor $(-1)^{n+1}$ is retained.

Source: derived here. -/
lemma native_signed_delta_precomp_eq_zero {S : ShortComplex C} (hS : S.ShortExact)
    (X : C) (n : ℕ) (e : Ext S.X₂ X n) :
    Ext.δ hS n (n + 1) rfl ((Ext.mk₀ S.f).comp e (zero_add n)) = 0 := by
  simp only [Ext.δ_apply, ShortComplex.ShortExact.extClass_comp_assoc, smul_zero]

/-- **A zero native signed connecting class has an actual resolution cocycle lift.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$ and $\mathrm{HasExt}^{w}\ C$.
For short exact $S=(A\xrightarrow{i}B\xrightarrow{p}D)$, $X:C$, $n:\mathbb N$,
$I:\mathrm{InjectiveResolution}\ X$ and $e\in\operatorname{Ext}^n_C(A,X)$, if the native
signed connecting map satisfies $\delta(e)=0$, then a cocycle $b:B\to I^n$ has
$\operatorname{Ext.mk}_0(i);\operatorname{ExtMk}_I(b)=e$.

Source: derived here. -/
lemma native_signed_delta_eq_zero_has_resolution_lift {S : ShortComplex C}
    (hS : S.ShortExact) {X : C} (I : InjectiveResolution X) (n : ℕ)
    (e : Ext S.X₁ X n) (he : Ext.δ hS n (n + 1) rfl e = 0) :
    ∃ (b : S.X₂ ⟶ I.cocomplex.X n) (hb : b ≫ I.cocomplex.d n (n + 1) = 0),
      (Ext.mk₀ S.f).comp (I.extMk b (n + 1) rfl hb) (zero_add n) = e := by
  obtain ⟨e₂, he₂⟩ := Ext.δ_exact₁ hS X e (n₁ := n + 1) rfl he
  obtain ⟨b, hb, h⟩ := I.extMk_surjective e₂ (n + 1) rfl
  exact ⟨b, hb, by rw [h]; exact he₂⟩

/-- **An actual resolution cocycle lift is exactly native signed connecting vanishing.**
Fix abelian $C:\mathrm{Type}\ u$ with $\mathrm{Category}^{v}$ and $\mathrm{HasExt}^{w}\ C$.
For short exact $S=(A\xrightarrow{i}B\xrightarrow{p}D)$, $X:C$, $n:\mathbb N$,
$I:\mathrm{InjectiveResolution}\ X$ and $e\in\operatorname{Ext}^n_C(A,X)$,
$\delta(e)=0$ iff $e=\operatorname{Ext.mk}_0(i);\operatorname{ExtMk}_I(b)$ for a cocycle
$b:B\to I^n$. This statement uses the original maps $i,d_I$ and the native signed $\delta$.

Source: derived here. -/
lemma native_signed_delta_eq_zero_iff_resolution_lift {S : ShortComplex C}
    (hS : S.ShortExact) {X : C} (I : InjectiveResolution X) (n : ℕ)
    (e : Ext S.X₁ X n) :
    Ext.δ hS n (n + 1) rfl e = 0 ↔
      ∃ (b : S.X₂ ⟶ I.cocomplex.X n) (hb : b ≫ I.cocomplex.d n (n + 1) = 0),
        (Ext.mk₀ S.f).comp (I.extMk b (n + 1) rfl hb) (zero_add n) = e := by
  constructor
  · exact native_signed_delta_eq_zero_has_resolution_lift hS I n e
  · rintro ⟨b, hb, rfl⟩
    exact native_signed_delta_precomp_eq_zero hS X n _

end CategoryTheory.Abelian
