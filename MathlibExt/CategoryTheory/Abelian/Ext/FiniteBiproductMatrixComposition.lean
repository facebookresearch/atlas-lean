/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.CategoryTheory.Abelian.Ext.FiniteBiproductMatrix
meta import Lean.Elab.Tactic.Omega

/-!
**Native Yoneda composition is finite multiplication of the original Ext components.**

Let $B_X,B_Y,B_Z$ be actual supplied finite biproduct bicones in an
abelian category. For $e\in\operatorname{Ext}^p(B_X,B_Y)$ and
$f\in\operatorname{Ext}^q(B_Y,B_Z)$, the source-index-first $(i,k)$
entry of their native Yoneda product is
$\sum_j e_{ij}\circledast f_{jk}$, using the original degree sum $p+q=n$.

The proof uses the existing native Ext biproduct reconstruction for the
actual middle coefficient object and native associativity. It assumes no
invertibility, replacement resolution model or desired comparison isomorphism.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open scoped BigOperators

namespace CategoryTheory.Ext

universe uC vC w uI uJ uK

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{w} C]
  {I : Type uI} [Fintype I] {J : Type uJ} [Fintype J] {K : Type uK} [Fintype K]
  {X : I → C} {Y : J → C} {Z : K → C} {BX : Bicone X} {BY : Bicone Y} {BZ : Bicone Z}
  (hX : BX.IsBilimit) (hY : BY.IsBilimit) (hZ : BZ.IsBilimit)

/-- **Original source pullback of a native Yoneda product.**

For a degree-zero source arrow $u:X\to X'$, pulling back a Yoneda
product by $u$ agrees with pulling back its first factor. The original
nonnegative degree equality is retained.

Source: derived here.
-/
theorem mk₀_source_comp {A A' B D : C} {p q n : ℕ}
    (u : A ⟶ A') (e : Ext.{w} A' B p) (f : Ext.{w} B D q) (h : p + q = n) :
    (Ext.mk₀ u).comp (e.comp f h) (zero_add n) =
      ((Ext.mk₀ u).comp e (zero_add p)).comp f h := by
  exact (Ext.comp_assoc (Ext.mk₀ u) e f (zero_add p) h (by omega)).symm

/-- **The original middle biproduct decomposes every native Ext coefficient.**

For $f\in\operatorname{Ext}^q(B_Y,D)$, the existing native first-variable
biproduct reader reconstructs $f$ from its actual source inclusions and projections.

Source: derived here.
-/
theorem native_middle_biproduct_reconstruction {D : C} (q : ℕ) (f : Ext.{w} BY.pt D q) :
    f = ∑ j : J, (Ext.mk₀ (BY.π j)).comp
      ((Ext.mk₀ (BY.ι j)).comp f (zero_add q)) (zero_add q) := by
  have h := (Ext.biproductAddEquiv hY D q).symm_apply_apply f
  change (∑ j : J, (Ext.mk₀ (BY.π j)).comp
    ((Ext.mk₀ (BY.ι j)).comp f (zero_add q)) (zero_add q)) = f at h
  exact h.symm

/-- **The source/coefficient entries of Yoneda composition have the original matrix sum.**

For $p+q=n$, the $(i,k)$ entry of $e\circledast f$ is the sum
over the original middle indices $j$ of $e_{ij}\circledast f_{jk}$.
Each entry is obtained using the native degree-zero source and coefficient maps.

Source: derived here.
-/
theorem finiteBiproductMatrixAddEquiv_comp {p q n : ℕ}
    (e : Ext.{w} BX.pt BY.pt p) (f : Ext.{w} BY.pt BZ.pt q) (h : p + q = n)
    (i : I) (k : K) :
    finiteBiproductMatrixAddEquiv hX hZ n (e.comp f h) i k =
      ∑ j : J, (finiteBiproductMatrixAddEquiv hX hY p e i j).comp
        (finiteBiproductMatrixAddEquiv hY hZ q f j k) h := by
  rw [finiteBiproductMatrixAddEquiv_apply, mk₀_source_comp,
    Ext.comp_assoc_of_third_deg_zero]
  rw [native_middle_biproduct_reconstruction hY q (f.comp (Ext.mk₀ (BZ.π k)) (add_zero q)),
    Ext.comp_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← Ext.comp_assoc_of_second_deg_zero, ← Ext.comp_assoc_of_third_deg_zero]
  rfl

/-- **The finite matrix of the actual Yoneda product is the original convolution.**

For the same original biproduct data, all source/coefficient entries of the
native product are given by the displayed finite Yoneda matrix multiplication.

Source: derived here.
-/
theorem finiteBiproductMatrixAddEquiv_comp_function {p q n : ℕ}
    (e : Ext.{w} BX.pt BY.pt p) (f : Ext.{w} BY.pt BZ.pt q) (h : p + q = n) :
    finiteBiproductMatrixAddEquiv hX hZ n (e.comp f h) =
      fun i k => ∑ j : J, (finiteBiproductMatrixAddEquiv hX hY p e i j).comp
        (finiteBiproductMatrixAddEquiv hY hZ q f j k) h := by
  funext i k
  exact finiteBiproductMatrixAddEquiv_comp hX hY hZ e f h i k

end CategoryTheory.Ext
