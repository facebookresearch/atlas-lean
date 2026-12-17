/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-!
# Corner products in Yoneda Ext

In an abelian category, a source morphism $f$ and target morphism $i$ form a corner
$i_*f^*\alpha$ of an Ext class $\alpha$. The Yoneda product of two corners retains
their original source and target maps and combines their middle maps by composition.

A zero middle composite makes the product zero; an identity middle composite leaves
the original Yoneda product. Further exact coefficient functors retain all corner maps
and the corresponding products. These identities apply in arbitrary Ext degrees and
provide the multiplication laws for genuine matrix classes on finite direct sums.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w w' u v u' v'

namespace CategoryTheory.Abelian.Ext

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
variable {A B D E W Y Z : C}

/-- **Associativity with an original source morphism.** For $f:W\to A$,
$\alpha\in\operatorname{Ext}^p(A,B)$ and $\beta\in\operatorname{Ext}^q(B,D)$,
source precomposition by $f$ retains their Yoneda product in every compatible degree.

Source: derived here.
-/
theorem yoneda_mk₀_comp_assoc (f : W ⟶ A) {p q t : ℕ}
    (α : Ext.{w} A B p) (β : Ext.{w} B D q) (h : p + q = t) :
    ((Ext.mk₀ f).comp α (zero_add p)).comp β h =
      (Ext.mk₀ f).comp (α.comp β h) (zero_add t) := by
  simpa only [zero_add] using
    Ext.comp_assoc (Ext.mk₀ f) α β (zero_add p) h (by simpa only [zero_add] using h)

/-- **Multiplication through original target/source corners.** For $i:B\to Y$,
$g:Y\to D$, $k:E\to Z$ and compatible classes $\alpha\in\operatorname{Ext}^p(A,B)$,
$\beta\in\operatorname{Ext}^q(D,E)$, their product retains the original middle map $gi$
and final target map.

Source: derived here.
-/
theorem yoneda_target_corner_comp (i : B ⟶ Y) (g : Y ⟶ D) (k : E ⟶ Z)
    {p q t : ℕ} (α : Ext.{w} A B p) (β : Ext.{w} D E q) (h : p + q = t) :
    (α.comp (Ext.mk₀ i) (add_zero p)).comp
        (((Ext.mk₀ g).comp β (zero_add q)).comp (Ext.mk₀ k) (add_zero q)) h =
      (α.comp ((Ext.mk₀ (i ≫ g)).comp β (zero_add q)) h).comp
        (Ext.mk₀ k) (add_zero t) := by
  rw [← Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_second_deg_zero,
    Ext.mk₀_comp_mk₀_assoc]

/-- **The original middle composite in corner multiplication.** For source and target
maps $f:W\to A$, $i:B\to Y$, $g:Y\to D$, $k:E\to Z$ and compatible Ext classes
$\alpha\in\operatorname{Ext}^p(A,B)$, $\beta\in\operatorname{Ext}^q(D,E)$, their
corner product has exactly the middle map $gi:B\to D$.

Source: derived here.
-/
theorem yoneda_corner_comp (f : W ⟶ A) (i : B ⟶ Y) (g : Y ⟶ D) (k : E ⟶ Z)
    {p q t : ℕ} (α : Ext.{w} A B p) (β : Ext.{w} D E q) (h : p + q = t) :
    (((Ext.mk₀ f).comp α (zero_add p)).comp (Ext.mk₀ i) (add_zero p)).comp
        (((Ext.mk₀ g).comp β (zero_add q)).comp (Ext.mk₀ k) (add_zero q)) h =
      ((Ext.mk₀ f).comp
        (α.comp ((Ext.mk₀ (i ≫ g)).comp β (zero_add q)) h) (zero_add t)).comp
        (Ext.mk₀ k) (add_zero t) := by
  rw [yoneda_target_corner_comp, yoneda_mk₀_comp_assoc]

/-- **A zero middle map annihilates corner products.** For compatible corner classes
in an abelian category, if the original maps satisfy $gi=0$, their Yoneda product is
zero in the original target Ext group.

Source: derived here.
-/
theorem yoneda_corner_comp_zero (f : W ⟶ A) (i : B ⟶ Y) (g : Y ⟶ D) (k : E ⟶ Z)
    (hi : i ≫ g = 0) {p q t : ℕ}
    (α : Ext.{w} A B p) (β : Ext.{w} D E q) (h : p + q = t) :
    (((Ext.mk₀ f).comp α (zero_add p)).comp (Ext.mk₀ i) (add_zero p)).comp
      (((Ext.mk₀ g).comp β (zero_add q)).comp (Ext.mk₀ k) (add_zero q)) h = 0 := by
  rw [yoneda_corner_comp, hi]
  simp only [Ext.mk₀_zero, Ext.zero_comp, Ext.comp_zero]

/-- **An identity middle map retains the original product.** For compatible corner
classes with $i:B\to Y$, $g:Y\to B$ and $gi=1_B$, the product is the source/target
corner of the original Yoneda product $\alpha\beta$.

Source: derived here.
-/
theorem yoneda_corner_comp_id (f : W ⟶ A) (i : B ⟶ Y) (g : Y ⟶ B) (k : E ⟶ Z)
    (hi : i ≫ g = 𝟙 B) {p q t : ℕ}
    (α : Ext.{w} A B p) (β : Ext.{w} B E q) (h : p + q = t) :
    (((Ext.mk₀ f).comp α (zero_add p)).comp (Ext.mk₀ i) (add_zero p)).comp
        (((Ext.mk₀ g).comp β (zero_add q)).comp (Ext.mk₀ k) (add_zero q)) h =
      ((Ext.mk₀ f).comp (α.comp β h) (zero_add t)).comp (Ext.mk₀ k) (add_zero t) := by
  rw [yoneda_corner_comp, hi, Ext.mk₀_id_comp]

variable {C' : Type u'} [Category.{v'} C'] [Abelian C'] [HasExt.{w'} C']
variable (F : C ⥤ C') [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- **Exact coefficient transport of corner products.** An additive exact functor
between abelian categories maps a Yoneda product of two corners to the product of the
same mapped Ext classes with all four original corner morphisms mapped by that functor.

Source: derived here.
-/
theorem yoneda_corner_comp_mapExactFunctor
    (f : W ⟶ A) (i : B ⟶ Y) (g : Y ⟶ D) (k : E ⟶ Z) {p q t : ℕ}
    (α : Ext.{w} A B p) (β : Ext.{w} D E q) (h : p + q = t) :
    ((((Ext.mk₀ f).comp α (zero_add p)).comp (Ext.mk₀ i) (add_zero p)).comp
        (((Ext.mk₀ g).comp β (zero_add q)).comp (Ext.mk₀ k) (add_zero q)) h).mapExactFunctor F =
      (((Ext.mk₀ (F.map f)).comp (α.mapExactFunctor F) (zero_add p)).comp
          (Ext.mk₀ (F.map i)) (add_zero p)).comp
        (((Ext.mk₀ (F.map g)).comp (β.mapExactFunctor F) (zero_add q)).comp
          (Ext.mk₀ (F.map k)) (add_zero q)) h := by
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]

end CategoryTheory.Abelian.Ext
