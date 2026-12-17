/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.CategoryTheory.Abelian.Ext.DegreeOneYonedaPowers
meta import Lean.Elab.Tactic.Omega

/-!
**Iterated positive source connecting maps of a projective self-extension.**

Let $0\to X\to P\to X\to0$ be an actual short exact self-extension
with projective middle object and original class $\sigma$. For every
$m,n\ge0$ and coefficient object $Y$, native Yoneda precomposition by
$\sigma^m$ is an additive equivalence
$\operatorname{Ext}^{n+1}(X,Y)\simeq_+\operatorname{Ext}^{n+m+1}(X,Y)$.
It is the actual iterate of the earned positive source connecting map.

The original degree equality is explicit, and every coefficient arrow
commutes with this equivalence. No expected inverse or Ext-vanishing
premise is supplied.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext

universe uC vC w

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{w} C]
  {X P : C} {i : X ⟶ P} {p : P ⟶ X} {hip : i ≫ p = 0}
  (hS : (ShortComplex.mk i p hip).ShortExact) [Projective P]

/-- **Every original self-extension power gives a bijective positive source map.**

For $m,n\ge0$, the original class $\sigma^m$ acts bijectively by
precomposition from degree $n+1$ to degree $n+m+1$. The zero power
is the original identity; each succeeding power adds the native connecting map.

Source: derived here.
-/
theorem iteratedProjectiveSelfExtensionConnecting_bijective (Y : C) (n m : ℕ) :
    Function.Bijective ((degreeOneYonedaPower hS.extClass m).precomp Y
      (show m + (n + 1) = n + m + 1 by omega)) := by
  induction m with
  | zero =>
      constructor
      · intro a b h
        change (Ext.mk₀ (𝟙 X)).comp a (zero_add (n + 1)) =
          (Ext.mk₀ (𝟙 X)).comp b (zero_add (n + 1)) at h
        simpa only [Ext.mk₀_id_comp] using h
      · intro a
        refine ⟨a, ?_⟩
        change (Ext.mk₀ (𝟙 X)).comp a (zero_add (n + 1)) = a
        exact Ext.mk₀_id_comp a
  | succ m ih =>
      have hmap : (degreeOneYonedaPower hS.extClass (m + 1)).precomp Y
            (show (m + 1) + (n + 1) = n + (m + 1) + 1 by omega) =
          (hS.extClass.precomp Y (show 1 + (n + m + 1) = n + m + 2 by omega)).comp
            ((degreeOneYonedaPower hS.extClass m).precomp Y
              (show m + (n + 1) = n + m + 1 by omega)) := by
        apply AddMonoidHom.ext
        intro a
        change (hS.extClass.comp (degreeOneYonedaPower hS.extClass m) (by omega)).comp
            a (by omega) =
          hS.extClass.comp ((degreeOneYonedaPower hS.extClass m).comp a (by omega)) (by omega)
        exact Ext.comp_assoc hS.extClass (degreeOneYonedaPower hS.extClass m) a
          (by omega) (by omega) (by omega)
      rw [hmap]
      exact (projectiveMiddleSourceConnecting_bijective hS Y (n + m)).comp ih

/-- **The iterated original Yoneda product defines an earned additive equivalence.**

For $m,n\ge0$, form the additive equivalence from the actual bijective
map $a\mapsto\sigma^m\circledast a$, at its original positive Ext endpoints.

Source: derived here.
-/
def iteratedProjectiveSelfExtensionConnectingEquiv (Y : C) (n m : ℕ) :
    Ext.{w} X Y (n + 1) ≃+ Ext.{w} X Y (n + m + 1) :=
  AddEquiv.ofBijective ((degreeOneYonedaPower hS.extClass m).precomp Y (by omega))
    (iteratedProjectiveSelfExtensionConnecting_bijective hS Y n m)

/-- **The original forward map is precisely precomposition by the original power.**

For $a\in\operatorname{Ext}^{n+1}(X,Y)$, the iterated equivalence
has value $\sigma^m\circledast a$ at degree $n+m+1$.

Source: derived here.
-/
theorem iteratedProjectiveSelfExtensionConnectingEquiv_apply (Y : C) (n m : ℕ)
    (a : Ext.{w} X Y (n + 1)) :
    iteratedProjectiveSelfExtensionConnectingEquiv hS Y n m a =
      (degreeOneYonedaPower hS.extClass m).comp a
        (show m + (n + 1) = n + m + 1 by omega) := rfl

/-- **The original iterated connecting product detects positive Ext zero.**

For $m,n\ge0$, $\sigma^m\circledast a=0$ if and only if the
original positive class $a$ is zero.

Source: derived here.
-/
theorem iteratedProjectiveSelfExtensionConnecting_eq_zero_iff (Y : C) (n m : ℕ)
    (a : Ext.{w} X Y (n + 1)) :
    (degreeOneYonedaPower hS.extClass m).comp a
        (show m + (n + 1) = n + m + 1 by omega) = 0 ↔ a = 0 := by
  constructor
  · intro h
    apply (iteratedProjectiveSelfExtensionConnecting_bijective hS Y n m).injective
    exact h.trans (map_zero ((degreeOneYonedaPower hS.extClass m).precomp Y (by omega))).symm
  · rintro rfl
    exact map_zero ((degreeOneYonedaPower hS.extClass m).precomp Y (by omega))

/-- **Every original iterated connecting equivalence preserves coefficient arrows.**

For $f:Y\to Z$, the original coefficient map commutes with
$a\mapsto\sigma^m\circledast a$ for every positive source degree.

Source: derived here.
-/
theorem iteratedProjectiveSelfExtensionConnectingEquiv_coefficient (n m : ℕ) {Y Z : C}
    (a : Ext.{w} X Y (n + 1)) (f : Y ⟶ Z) :
    (iteratedProjectiveSelfExtensionConnectingEquiv hS Y n m a).comp
        (Ext.mk₀ f) (add_zero (n + m + 1)) =
      iteratedProjectiveSelfExtensionConnectingEquiv hS Z n m
        (a.comp (Ext.mk₀ f) (add_zero (n + 1))) := by
  simp only [iteratedProjectiveSelfExtensionConnectingEquiv_apply]
  exact Ext.comp_assoc_of_third_deg_zero (degreeOneYonedaPower hS.extClass m) a
    (Ext.mk₀ f) (by omega)

/-- **The actual inverse retains the original power-product equation.**

For $b\in\operatorname{Ext}^{n+m+1}(X,Y)$, the constructed inverse
is an original class whose Yoneda product with $\sigma^m$ is $b$.

Source: derived here.
-/
theorem iteratedProjectiveSelfExtensionConnectingEquiv_apply_symm (Y : C) (n m : ℕ)
    (b : Ext.{w} X Y (n + m + 1)) :
    (degreeOneYonedaPower hS.extClass m).comp
        ((iteratedProjectiveSelfExtensionConnectingEquiv hS Y n m).symm b)
        (show m + (n + 1) = n + m + 1 by omega) = b :=
  (iteratedProjectiveSelfExtensionConnectingEquiv hS Y n m).apply_symm_apply b

end CategoryTheory.Abelian.Ext
