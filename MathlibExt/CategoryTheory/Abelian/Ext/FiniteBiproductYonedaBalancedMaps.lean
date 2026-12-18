/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.CategoryTheory.Abelian.Ext.FiniteBiproductMatrixCoefficientMaps

/-!
**The original Yoneda matrix pairing balances arbitrary intermediate coefficient maps.**

Let $B_X,B_Y,B_V,B_Z$ be supplied finite bilimit bicones in an abelian
category. For $u:B_Y\to B_V$, $e\in\operatorname{Ext}^p(B_X,B_Y)$
and $f\in\operatorname{Ext}^q(B_V,B_Z)$, postcomposing $e$ by $u$
before the product equals pulling back $f$ by $u$ before the product.
The two sides use different original intermediate families; $u$ need not
be invertible. Their degree-$n$ matrices agree for the given $p+q=n$.

Source and terminal coefficient maps also commute with this matrix pairing.
These are the component formulas for the native Yoneda pairing itself.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open scoped BigOperators

namespace CategoryTheory.Ext

universe uC vC w uI uJ uK uL uA uD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{w} C]
  {I : Type uI} [Fintype I] {J : Type uJ} [Fintype J]
  {K : Type uK} [Fintype K] {L : Type uL} [Fintype L]
  {A : Type uA} [Fintype A] {D : Type uD} [Fintype D]
  {X : I → C} {Y : J → C} {V : K → C} {Z : L → C} {W : A → C} {T : D → C}
  {BX : Bicone X} {BY : Bicone Y} {BV : Bicone V} {BZ : Bicone Z}
  {BA : Bicone W} {BD : Bicone T}

/-- **The finite Yoneda pairing balances an arbitrary middle coefficient arrow.**

For $u:B_Y\to B_V$, the matrix product of $u_*e$ with $f$
equals the matrix product of $e$ with $u^*f$. The original finite
families $Y_j$ and $V_k$ may differ.

Source: derived here.
-/
theorem finiteYonedaMatrixMul_middle_balance
    (hX : BX.IsBilimit) (hY : BY.IsBilimit) (hV : BV.IsBilimit) (hZ : BZ.IsBilimit)
    {p q n : ℕ} (e : Ext.{w} BX.pt BY.pt p) (u : BY.pt ⟶ BV.pt)
    (f : Ext.{w} BV.pt BZ.pt q) (h : p + q = n) :
    finiteYonedaMatrixMul
        (finiteBiproductMatrixAddEquiv hX hV p (e.comp (Ext.mk₀ u) (add_zero p)))
        (finiteBiproductMatrixAddEquiv hV hZ q f) h =
      finiteYonedaMatrixMul (finiteBiproductMatrixAddEquiv hX hY p e)
        (finiteBiproductMatrixAddEquiv hY hZ q ((Ext.mk₀ u).comp f (zero_add q))) h := by
  rw [← finiteBiproductMatrixAddEquiv_mul hX hV hZ,
    ← finiteBiproductMatrixAddEquiv_mul hX hY hZ, Ext.comp_assoc_of_second_deg_zero]

/-- **Source transport commutes with the finite Yoneda matrix product.**

For $a:B_A\to B_X$, the matrix of $a^*(e\circledast f)$
is the product of the matrix of $a^*e$ with the original matrix of $f$.

Source: derived here.
-/
theorem finiteYonedaMatrixMul_source_naturality
    (hA : BA.IsBilimit) (hX : BX.IsBilimit) (hY : BY.IsBilimit) (hZ : BZ.IsBilimit)
    {p q n : ℕ} (a : BA.pt ⟶ BX.pt) (e : Ext.{w} BX.pt BY.pt p)
    (f : Ext.{w} BY.pt BZ.pt q) (h : p + q = n) :
    finiteBiproductMatrixAddEquiv hA hZ n
        ((Ext.mk₀ a).comp (e.comp f h) (zero_add n)) =
      finiteYonedaMatrixMul
        (finiteBiproductMatrixAddEquiv hA hY p ((Ext.mk₀ a).comp e (zero_add p)))
        (finiteBiproductMatrixAddEquiv hY hZ q f) h := by
  rw [mk₀_source_comp, finiteBiproductMatrixAddEquiv_mul hA hY hZ]

/-- **Terminal coefficient transport commutes with the finite Yoneda matrix product.**

For $b:B_Z\to B_D$, the matrix of $b_*(e\circledast f)$
is the product of the original matrix of $e$ with the matrix of $b_*f$.

Source: derived here.
-/
theorem finiteYonedaMatrixMul_target_naturality
    (hX : BX.IsBilimit) (hY : BY.IsBilimit) (hZ : BZ.IsBilimit) (hD : BD.IsBilimit)
    {p q n : ℕ} (e : Ext.{w} BX.pt BY.pt p) (f : Ext.{w} BY.pt BZ.pt q)
    (b : BZ.pt ⟶ BD.pt) (h : p + q = n) :
    finiteBiproductMatrixAddEquiv hX hD n ((e.comp f h).comp (Ext.mk₀ b) (add_zero n)) =
      finiteYonedaMatrixMul (finiteBiproductMatrixAddEquiv hX hY p e)
        (finiteBiproductMatrixAddEquiv hY hD q (f.comp (Ext.mk₀ b) (add_zero q))) h := by
  rw [Ext.comp_assoc_of_third_deg_zero, finiteBiproductMatrixAddEquiv_mul hX hY hD]

/-- **Both outside coefficient maps preserve the original Yoneda pairing.**

For $a:B_A\to B_X$ and $b:B_Z\to B_D$, the matrix of
$b_*a^*(e\circledast f)$ is the product of the matrices of $a^*e$
and $b_*f$. Neither outside coefficient arrow is assumed invertible.

Source: derived here.
-/
theorem finiteYonedaMatrixMul_source_target_naturality
    (hA : BA.IsBilimit) (hX : BX.IsBilimit) (hY : BY.IsBilimit)
    (hZ : BZ.IsBilimit) (hD : BD.IsBilimit) {p q n : ℕ}
    (a : BA.pt ⟶ BX.pt) (e : Ext.{w} BX.pt BY.pt p)
    (f : Ext.{w} BY.pt BZ.pt q) (b : BZ.pt ⟶ BD.pt) (h : p + q = n) :
    finiteBiproductMatrixAddEquiv hA hD n
        (((Ext.mk₀ a).comp (e.comp f h) (zero_add n)).comp (Ext.mk₀ b) (add_zero n)) =
      finiteYonedaMatrixMul
        (finiteBiproductMatrixAddEquiv hA hY p ((Ext.mk₀ a).comp e (zero_add p)))
        (finiteBiproductMatrixAddEquiv hY hD q (f.comp (Ext.mk₀ b) (add_zero q))) h := by
  rw [mk₀_source_comp, Ext.comp_assoc_of_third_deg_zero,
    finiteBiproductMatrixAddEquiv_mul hA hY hD]

end CategoryTheory.Ext
