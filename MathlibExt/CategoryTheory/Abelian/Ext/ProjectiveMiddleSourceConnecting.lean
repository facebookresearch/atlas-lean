/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
meta import Lean.Elab.Tactic.Omega

/-!
**The positive source-connecting isomorphism of a projective-middle extension.**

Let $0\to K\to P\to L\to0$ be a supplied short exact sequence in an
abelian category with the stated Ext universe, and suppose the actual middle
object $P$ is projective. For every $n\ge0$ and coefficient object $Y$, the
original source connecting map is an additive equivalence
$\operatorname{Ext}^{n+1}(K,Y)\simeq_+\operatorname{Ext}^{n+2}(L,Y)$.
Its forward map is native Yoneda precomposition by the original extension class.

Native projective Ext vanishing and native long-exact source lemmas prove
bijectivity. The construction supplies no expected isomorphism or Ext-vanishing
premise. Original coefficient arrows commute with both directions.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext

universe uC vC w

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{w} C]
  {S : ShortComplex C} (hS : S.ShortExact) [Projective S.X₂]

/-- **The actual positive source connecting map is bijective.**

For a short exact $0\to K\to P\to L\to0$ with projective $P$,
Yoneda precomposition by its original extension class maps
$\operatorname{Ext}^{n+1}(K,Y)$ bijectively to
$\operatorname{Ext}^{n+2}(L,Y)$ for every $n\ge0$.

Source: derived here.
-/
theorem projectiveMiddleSourceConnecting_bijective (Y : C) (n : ℕ) :
    Function.Bijective (hS.extClass.precomp Y (show 1 + (n + 1) = n + 2 by omega)) := by
  constructor
  · intro a b hab
    have hz : hS.extClass.comp (a - b) (show 1 + (n + 1) = n + 2 by omega) = 0 := by
      change (hS.extClass.precomp Y (by omega)) (a - b) = 0
      rw [map_sub, hab, sub_self]
    obtain ⟨p, hp⟩ := contravariant_sequence_exact₁ hS Y (a - b) (by omega) hz
    have hp0 : p = 0 := eq_zero_of_projective p
    have hab0 : a - b = 0 := by
      simpa only [hp0, Ext.comp_zero] using hp.symm
    exact sub_eq_zero.mp hab0
  · intro a
    have hz : (Ext.mk₀ S.g).comp a (zero_add (n + 2)) = 0 :=
      eq_zero_of_projective ((Ext.mk₀ S.g).comp a (zero_add (n + 2)))
    exact contravariant_sequence_exact₃ hS Y a hz (by omega)

/-- **The additive source-connecting equivalence is earned from the supplied extension.**

Let $0\to K\to P\to L\to0$ be short exact in an abelian category, with
projective $P$ and Ext in universe $w$. For $Y$ and $n\ge0$, the original
map $a\mapsto[S]\circledast a$ is the additive equivalence
$\operatorname{Ext}^{n+1}(K,Y)\simeq_+\operatorname{Ext}^{n+2}(L,Y)$.

Source: derived here.
-/
def projectiveMiddleSourceConnectingEquiv (Y : C) (n : ℕ) :
    Ext.{w} S.X₁ Y (n + 1) ≃+ Ext.{w} S.X₃ Y (n + 2) :=
  AddEquiv.ofBijective (hS.extClass.precomp Y (by omega))
    (projectiveMiddleSourceConnecting_bijective hS Y n)

/-- **The forward equivalence is the original native Yoneda product.**

For $a\in\operatorname{Ext}^{n+1}(K,Y)$, its image is
$[S]\circledast a\in\operatorname{Ext}^{n+2}(L,Y)$.

Source: derived here.
-/
theorem projectiveMiddleSourceConnectingEquiv_apply (Y : C) (n : ℕ)
    (a : Ext.{w} S.X₁ Y (n + 1)) :
    projectiveMiddleSourceConnectingEquiv hS Y n a =
      hS.extClass.comp a (show 1 + (n + 1) = n + 2 by omega) := rfl

/-- **The inverse recovers an original positive class from its connecting product.**

Applying the original Yoneda connecting map to the constructed inverse
returns every $a\in\operatorname{Ext}^{n+2}(L,Y)$.

Source: derived here.
-/
theorem projectiveMiddleSourceConnectingEquiv_apply_symm (Y : C) (n : ℕ)
    (a : Ext.{w} S.X₃ Y (n + 2)) :
    hS.extClass.comp ((projectiveMiddleSourceConnectingEquiv hS Y n).symm a)
        (show 1 + (n + 1) = n + 2 by omega) = a :=
  (projectiveMiddleSourceConnectingEquiv hS Y n).apply_symm_apply a

/-- **The original connecting product detects zero in positive degree.**

For a projective-middle short exact sequence, $[S]\circledast a=0$
if and only if the original positive Ext class $a$ is zero.

Source: derived here.
-/
theorem projectiveMiddleSourceConnecting_eq_zero_iff (Y : C) (n : ℕ)
    (a : Ext.{w} S.X₁ Y (n + 1)) :
    hS.extClass.comp a (show 1 + (n + 1) = n + 2 by omega) = 0 ↔ a = 0 := by
  constructor
  · intro h
    apply (projectiveMiddleSourceConnecting_bijective hS Y n).injective
    exact h.trans (map_zero (hS.extClass.precomp Y (by omega))).symm
  · rintro rfl
    exact map_zero (hS.extClass.precomp Y (by omega))

/-- **The connecting equivalence preserves original coefficient arrows.**

For $f:Y\to Z$, applying the original coefficient map after
$[S]\circledast a$ agrees with first applying $f_*$ to $a$ and
then taking the original connecting product.

Source: derived here.
-/
theorem projectiveMiddleSourceConnectingEquiv_coefficient (n : ℕ) {Y Z : C}
    (a : Ext.{w} S.X₁ Y (n + 1)) (f : Y ⟶ Z) :
    (projectiveMiddleSourceConnectingEquiv hS Y n a).comp (Ext.mk₀ f) (add_zero (n + 2)) =
      projectiveMiddleSourceConnectingEquiv hS Z n (a.comp (Ext.mk₀ f) (add_zero (n + 1))) := by
  simp only [projectiveMiddleSourceConnectingEquiv_apply]
  exact Ext.comp_assoc_of_third_deg_zero hS.extClass a (Ext.mk₀ f) (by omega)

/-- **The inverse connecting equivalence preserves original coefficient arrows.**

For $f:Y\to Z$, undoing the original connecting product after $f_*$
agrees with applying $f_*$ to the original inverse class.

Source: derived here.
-/
theorem projectiveMiddleSourceConnectingEquiv_symm_coefficient (n : ℕ) {Y Z : C}
    (a : Ext.{w} S.X₃ Y (n + 2)) (f : Y ⟶ Z) :
    (projectiveMiddleSourceConnectingEquiv hS Z n).symm
        (a.comp (Ext.mk₀ f) (add_zero (n + 2))) =
      ((projectiveMiddleSourceConnectingEquiv hS Y n).symm a).comp
        (Ext.mk₀ f) (add_zero (n + 1)) := by
  apply (projectiveMiddleSourceConnectingEquiv hS Z n).injective
  rw [(projectiveMiddleSourceConnectingEquiv hS Z n).apply_symm_apply,
    ← projectiveMiddleSourceConnectingEquiv_coefficient hS,
    (projectiveMiddleSourceConnectingEquiv hS Y n).apply_symm_apply]

end CategoryTheory.Abelian.Ext
