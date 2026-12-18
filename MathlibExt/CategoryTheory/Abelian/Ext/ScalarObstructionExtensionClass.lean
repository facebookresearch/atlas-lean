/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
**A source scalar obstruction earns a nonzero original extension class.**

Let $R$ be a possibly noncommutative ring and let
$0\to K\xrightarrow{i}P\to L\to0$ be an actual short exact sequence of
$R$-modules in the stated Ext universe. Suppose a nonzero original $x\in K$
satisfies $i(x)=a y$ for some $a\in R$, $y\in P$, while $a$ annihilates
every original element of $K$. No $R$-linear retraction of $i$ can send
$i(x)$ back to $x$.

Native source Ext exactness in degree zero consequently proves that the
original extension class in $\operatorname{Ext}^1_R(L,K)$ is nonzero.
The hypothesis is original scalar/module data, rather than a desired Ext outcome.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace CategoryTheory.Abelian.Ext

universe uR v w

variable {R : Type uR} [Ring R] [HasExt.{w} (ModuleCat.{v} R)]
  {S : ShortComplex (ModuleCat.{v} R)} (hS : S.ShortExact)

/-- **The original scalar obstruction excludes a retraction of the first arrow.**

For $x\ne0$, $i(x)=ay$ and $aK=0$, every original $R$-linear
map $f:P\to K$ satisfies $f(i(x))=0$, so $f\circ i\ne1_K$.

Source: derived here.
-/
theorem no_retraction_of_scalar_obstruction (x : S.X₁) (y : S.X₂) (a : R)
    (hx : x ≠ 0) (hi : S.f x = a • y) (ha : ∀ z : S.X₁, a • z = 0)
    (f : S.X₂ ⟶ S.X₁) : S.f ≫ f ≠ 𝟙 S.X₁ := by
  intro h
  have he : f (S.f x) = x := by
    simpa only [CategoryTheory.comp_apply, ModuleCat.id_apply] using
      ConcreteCategory.congr_hom h x
  rw [hi] at he
  have hz : f (a • y) = 0 := by
    change f.hom (a • y) = 0
    rw [f.hom.map_smul, ha]
  exact hx (he.symm.trans hz)

/-- **The scalar obstruction proves the native extension class is nonzero.**

Let $R$ be a possibly noncommutative ring and
$0\to K\xrightarrow{i}P\to L\to0$ be an original short exact sequence.
For $0\ne x\in K$, $y\in P$ and $a\in R$, assume $i(x)=ay$ and
$az=0$ for every $z\in K$. Then $[S]\ne0$ in
$\operatorname{Ext}^1_R(L,K)$: native source exactness would otherwise
produce an $R$-linear retraction of $i$, contradicting the actual scalar data.

Source: derived here.
-/
theorem extClass_ne_zero_of_scalar_obstruction (x : S.X₁) (y : S.X₂) (a : R)
    (hx : x ≠ 0) (hi : S.f x = a • y) (ha : ∀ z : S.X₁, a • z = 0) :
    hS.extClass ≠ 0 := by
  intro h
  have hcomp : hS.extClass.comp (Ext.mk₀ (𝟙 S.X₁)) (show 1 + 0 = 1 from rfl) = 0 := by
    simpa only [Ext.comp_mk₀_id] using h
  obtain ⟨ξ, hξ⟩ := Ext.contravariant_sequence_exact₁ hS S.X₁
    (Ext.mk₀ (𝟙 S.X₁)) rfl hcomp
  obtain ⟨f, hf⟩ := (Ext.mk₀_bijective S.X₂ S.X₁).surjective ξ
  rw [← hf, Ext.mk₀_comp_mk₀] at hξ
  exact no_retraction_of_scalar_obstruction x y a hx hi ha f
    ((Ext.mk₀_bijective S.X₁ S.X₁).injective hξ)

end CategoryTheory.Abelian.Ext
