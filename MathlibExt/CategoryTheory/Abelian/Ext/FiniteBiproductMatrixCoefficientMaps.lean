/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.CategoryTheory.Abelian.Ext.FiniteYonedaMatrixMultiplication

/-!
**Source and coefficient transport of finite Yoneda matrices.**

Let $C$ be abelian with the stated Ext universe and let $B_A,B_X,B_Y,B_D$
be supplied finite bilimit bicones. For $u:B_A\to B_X$,
$v:B_Y\to B_D$ and $e\in\operatorname{Ext}^n(B_X,B_Y)$, the original
transport $v_*u^*e$ has entries
$\sum_j\sum_i (\iota_a;u;\pi_i)^*e_{ij}(\iota_j;v;\pi_d)_*$.
Here a semicolon lists arrows in their diagrammatic order, and each source
or coefficient action is the native degree-zero Yoneda action.

All coefficient arrows may be noninvertible. Identity, successive transport
and the finite matrix formulas retain the supplied source and target objects.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open scoped BigOperators

namespace CategoryTheory.Ext

universe uC vC w uA uI uJ uD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{w} C]
  {A : Type uA} [Fintype A] {I : Type uI} [Fintype I]
  {J : Type uJ} [Fintype J] {D : Type uD} [Fintype D]
  {W : A → C} {X : I → C} {Y : J → C} {Z : D → C}
  {BA : Bicone W} {BX : Bicone X} {BY : Bicone Y} {BD : Bicone Z}

/-- **A degree-zero Ext matrix is the matrix of the original morphism.**

For $u:B_X\to B_Y$, its $(i,j)$ Ext entry is
$[\pi_j\circ u\circ\iota_i]$ in degree zero.

Source: derived here.
-/
theorem finiteBiproductMatrixAddEquiv_mk₀ (hX : BX.IsBilimit) (hY : BY.IsBilimit)
    (u : BX.pt ⟶ BY.pt) (i : I) (j : J) :
    finiteBiproductMatrixAddEquiv hX hY 0 (Ext.mk₀ u) i j =
      Ext.mk₀ (BX.ι i ≫ u ≫ BY.π j) := by
  simp only [finiteBiproductMatrixAddEquiv_apply, Ext.mk₀_comp_mk₀, Category.assoc]

/-- **Source transport is left multiplication by the original source matrix.**

For $u:B_A\to B_X$, the $(a,j)$ entry of $u^*e$ is the sum over
$i$ of pullbacks of $e_{ij}$ along $\pi_i\circ u\circ\iota_a$.

Source: derived here.
-/
theorem finiteBiproductMatrixAddEquiv_precomp
    (hA : BA.IsBilimit) (hX : BX.IsBilimit) (hY : BY.IsBilimit)
    (n : ℕ) (u : BA.pt ⟶ BX.pt) (e : Ext.{w} BX.pt BY.pt n) (a : A) (j : J) :
    finiteBiproductMatrixAddEquiv hA hY n ((Ext.mk₀ u).comp e (zero_add n)) a j =
      ∑ i : I, (Ext.mk₀ (BA.ι a ≫ u ≫ BX.π i)).comp
        (finiteBiproductMatrixAddEquiv hX hY n e i j) (zero_add n) := by
  simpa only [finiteBiproductMatrixAddEquiv_mk₀] using
    finiteBiproductMatrixAddEquiv_comp hA hX hY (Ext.mk₀ u) e (zero_add n) a j

/-- **Coefficient transport is right multiplication by the original coefficient matrix.**

For $v:B_Y\to B_D$, the $(i,d)$ entry of $v_*e$ is the sum over
$j$ of postcompositions of $e_{ij}$ along $\pi_d\circ v\circ\iota_j$.

Source: derived here.
-/
theorem finiteBiproductMatrixAddEquiv_postcomp
    (hX : BX.IsBilimit) (hY : BY.IsBilimit) (hD : BD.IsBilimit)
    (n : ℕ) (e : Ext.{w} BX.pt BY.pt n) (v : BY.pt ⟶ BD.pt) (i : I) (d : D) :
    finiteBiproductMatrixAddEquiv hX hD n (e.comp (Ext.mk₀ v) (add_zero n)) i d =
      ∑ j : J, (finiteBiproductMatrixAddEquiv hX hY n e i j).comp
        (Ext.mk₀ (BY.ι j ≫ v ≫ BD.π d)) (add_zero n) := by
  simpa only [finiteBiproductMatrixAddEquiv_mk₀] using
    finiteBiproductMatrixAddEquiv_comp hX hY hD e (Ext.mk₀ v) (add_zero n) i d

/-- **Simultaneous source and coefficient transport has the original ordered double sum.**

The $(a,d)$ entry of $v_*u^*e$ sums first over the original coefficient
index $j$, then over the original source index $i$. Each summand is
$v_{jd*}(u_{ai}^*e_{ij})$ with the displayed original arrows.

Source: derived here.
-/
theorem finiteBiproductMatrixAddEquiv_precomp_postcomp
    (hA : BA.IsBilimit) (hX : BX.IsBilimit) (hY : BY.IsBilimit) (hD : BD.IsBilimit)
    (n : ℕ) (u : BA.pt ⟶ BX.pt) (e : Ext.{w} BX.pt BY.pt n)
    (v : BY.pt ⟶ BD.pt) (a : A) (d : D) :
    finiteBiproductMatrixAddEquiv hA hD n
        (((Ext.mk₀ u).comp e (zero_add n)).comp (Ext.mk₀ v) (add_zero n)) a d =
      ∑ j : J, ∑ i : I,
        ((Ext.mk₀ (BA.ι a ≫ u ≫ BX.π i)).comp
          (finiteBiproductMatrixAddEquiv hX hY n e i j) (zero_add n)).comp
            (Ext.mk₀ (BY.ι j ≫ v ≫ BD.π d)) (add_zero n) := by
  rw [finiteBiproductMatrixAddEquiv_postcomp hA hY hD]
  apply Finset.sum_congr rfl
  intro j hj
  rw [finiteBiproductMatrixAddEquiv_precomp hA hX hY, Ext.sum_comp]

/-- **The identity source arrow preserves every original Ext matrix entry.**

Pullback by $1_{B_X}$ retains the original degree-$n$ class and all of
its source and coefficient entries.

Source: derived here.
-/
theorem finiteBiproductMatrixAddEquiv_precomp_id
    (hX : BX.IsBilimit) (hY : BY.IsBilimit) (n : ℕ) (e : Ext.{w} BX.pt BY.pt n) :
    finiteBiproductMatrixAddEquiv hX hY n
        ((Ext.mk₀ (𝟙 BX.pt)).comp e (zero_add n)) =
      finiteBiproductMatrixAddEquiv hX hY n e := by
  rw [Ext.mk₀_id_comp]

/-- **The identity coefficient arrow preserves every original Ext matrix entry.**

Postcomposition by $1_{B_Y}$ retains all entries of the original
degree-$n$ Ext class.

Source: derived here.
-/
theorem finiteBiproductMatrixAddEquiv_postcomp_id
    (hX : BX.IsBilimit) (hY : BY.IsBilimit) (n : ℕ) (e : Ext.{w} BX.pt BY.pt n) :
    finiteBiproductMatrixAddEquiv hX hY n
        (e.comp (Ext.mk₀ (𝟙 BY.pt)) (add_zero n)) =
      finiteBiproductMatrixAddEquiv hX hY n e := by
  rw [Ext.comp_mk₀_id]

/-- **Successive source maps compose in their contravariant order.**

For $u:B_A\to B_X$ and $t:T\to B_A$, the matrix of $t^*u^*e$
is the matrix of $(u\circ t)^*e$. The original target family is retained.

Source: derived here.
-/
theorem finiteBiproductMatrixAddEquiv_precomp_comp
    {E : Type*} [Fintype E] {V : E → C} {BE : Bicone V}
    (hE : BE.IsBilimit) (hY : BY.IsBilimit) (n : ℕ)
    (t : BE.pt ⟶ BA.pt) (u : BA.pt ⟶ BX.pt) (e : Ext.{w} BX.pt BY.pt n) :
    finiteBiproductMatrixAddEquiv hE hY n
        ((Ext.mk₀ t).comp ((Ext.mk₀ u).comp e (zero_add n)) (zero_add n)) =
      finiteBiproductMatrixAddEquiv hE hY n
        ((Ext.mk₀ (t ≫ u)).comp e (zero_add n)) := by
  rw [Ext.mk₀_comp_mk₀_assoc]

/-- **Successive coefficient maps compose in their covariant order.**

For $v:B_Y\to B_D$ and $t:B_D\to T$, the matrix of $t_*v_*e$
is the matrix of $(t\circ v)_*e$, retaining the original source family.

Source: derived here.
-/
theorem finiteBiproductMatrixAddEquiv_postcomp_comp
    {E : Type*} [Fintype E] {V : E → C} {BE : Bicone V}
    (hX : BX.IsBilimit) (hE : BE.IsBilimit) (n : ℕ)
    (e : Ext.{w} BX.pt BY.pt n) (v : BY.pt ⟶ BD.pt) (t : BD.pt ⟶ BE.pt) :
    finiteBiproductMatrixAddEquiv hX hE n
        ((e.comp (Ext.mk₀ v) (add_zero n)).comp (Ext.mk₀ t) (add_zero n)) =
      finiteBiproductMatrixAddEquiv hX hE n
        (e.comp (Ext.mk₀ (v ≫ t)) (add_zero n)) := by
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

end CategoryTheory.Ext
