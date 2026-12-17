/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExt.CategoryTheory.Abelian.Ext.FiniteBiproductMatrixComposition
meta import Lean.Elab.Tactic.Omega

/-!
**Finite matrices with entries in the original graded Ext groups.**

Let $X_i,Y_j,Z_k$ be finite families in an abelian category $C$ with the
specified Ext universe. The first matrix index is its source and the second
its target. For $p+q=n$, multiplication is
$(a\star b)_{ik}=\sum_j a_{ij}\circledast b_{jk}$, using native Yoneda
composition. This multiplication is additive in both inputs and associative
with the displayed degree equalities. It uses no commutativity of composition.

For actual supplied biproduct bicones, reconstruction takes this product
to the native Yoneda product of the reconstructed original Ext classes.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open scoped BigOperators

namespace CategoryTheory.Ext

universe uC vC w uI uJ uK uL

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{w} C]
  {I : Type uI} [Fintype I] {J : Type uJ} [Fintype J]
  {K : Type uK} [Fintype K] {L : Type uL} [Fintype L]
  {X : I → C} {Y : J → C} {Z : K → C} {T : L → C}

/-- **Finite convolution in the original graded Ext groups.**

For $p+q=n$, the source-index-first product sums native Yoneda products
over the actual intermediate family $Y_j$.

Source: derived here.
-/
def finiteYonedaMatrixMul {p q n : ℕ}
    (a : (i : I) → (j : J) → Ext.{w} (X i) (Y j) p)
    (b : (j : J) → (k : K) → Ext.{w} (Y j) (Z k) q) (h : p + q = n) :
    (i : I) → (k : K) → Ext.{w} (X i) (Z k) n :=
  fun i k => ∑ j : J, (a i j).comp (b j k) h

/-- **The original Ext matrix reader preserves Yoneda multiplication.**

For actual bilimit bicones $B_X,B_Y,B_Z$, the matrix of $e\circledast f$
is the finite convolution of the two original matrices.

Source: derived here.
-/
theorem finiteBiproductMatrixAddEquiv_mul
    {BX : Bicone X} {BY : Bicone Y} {BZ : Bicone Z}
    (hX : BX.IsBilimit) (hY : BY.IsBilimit) (hZ : BZ.IsBilimit) {p q n : ℕ}
    (e : Ext.{w} BX.pt BY.pt p) (f : Ext.{w} BY.pt BZ.pt q) (h : p + q = n) :
    finiteBiproductMatrixAddEquiv hX hZ n (e.comp f h) =
      finiteYonedaMatrixMul (finiteBiproductMatrixAddEquiv hX hY p e)
        (finiteBiproductMatrixAddEquiv hY hZ q f) h :=
  finiteBiproductMatrixAddEquiv_comp_function hX hY hZ e f h

/-- **Native reconstruction preserves the finite graded matrix product.**

Reconstructing $a\star b$ gives the Yoneda product of the original
reconstructions of $a$ and $b$, at the original degree $n$.

Source: derived here.
-/
theorem finiteBiproductMatrix_reconstruct_mul
    {BX : Bicone X} {BY : Bicone Y} {BZ : Bicone Z}
    (hX : BX.IsBilimit) (hY : BY.IsBilimit) (hZ : BZ.IsBilimit) {p q n : ℕ}
    (a : (i : I) → (j : J) → Ext.{w} (X i) (Y j) p)
    (b : (j : J) → (k : K) → Ext.{w} (Y j) (Z k) q) (h : p + q = n) :
    (finiteBiproductMatrixAddEquiv hX hZ n).symm (finiteYonedaMatrixMul a b h) =
      ((finiteBiproductMatrixAddEquiv hX hY p).symm a).comp
        ((finiteBiproductMatrixAddEquiv hY hZ q).symm b) h := by
  apply (finiteBiproductMatrixAddEquiv hX hZ n).injective
  rw [(finiteBiproductMatrixAddEquiv hX hZ n).apply_symm_apply,
    finiteBiproductMatrixAddEquiv_mul hX hY hZ,
    (finiteBiproductMatrixAddEquiv hX hY p).apply_symm_apply,
    (finiteBiproductMatrixAddEquiv hY hZ q).apply_symm_apply]

/-- **Finite Yoneda multiplication is additive in its first matrix.**

For $p+q=n$, $(a+a')\star b=a\star b+a'\star b$ in each original
source and target component.

Source: derived here.
-/
theorem finiteYonedaMatrixMul_add_left {p q n : ℕ}
    (a a' : (i : I) → (j : J) → Ext.{w} (X i) (Y j) p)
    (b : (j : J) → (k : K) → Ext.{w} (Y j) (Z k) q) (h : p + q = n) :
    finiteYonedaMatrixMul (a + a') b h =
      finiteYonedaMatrixMul a b h + finiteYonedaMatrixMul a' b h := by
  funext i k
  simp only [finiteYonedaMatrixMul, Pi.add_apply, Ext.add_comp, Finset.sum_add_distrib]

/-- **Finite Yoneda multiplication is additive in its second matrix.**

For $p+q=n$, $a\star(b+b')=a\star b+a\star b'$ without changing
the order of any coefficient or Yoneda factor.

Source: derived here.
-/
theorem finiteYonedaMatrixMul_add_right {p q n : ℕ}
    (a : (i : I) → (j : J) → Ext.{w} (X i) (Y j) p)
    (b b' : (j : J) → (k : K) → Ext.{w} (Y j) (Z k) q) (h : p + q = n) :
    finiteYonedaMatrixMul a (b + b') h =
      finiteYonedaMatrixMul a b h + finiteYonedaMatrixMul a b' h := by
  funext i k
  simp only [finiteYonedaMatrixMul, Pi.add_apply, Ext.comp_add, Finset.sum_add_distrib]

/-- **Negating the first matrix negates the finite Yoneda product.**

The original additive inverses give $(-a)\star b=-(a\star b)$ in
degree $p+q=n$.

Source: derived here.
-/
theorem finiteYonedaMatrixMul_neg_left {p q n : ℕ}
    (a : (i : I) → (j : J) → Ext.{w} (X i) (Y j) p)
    (b : (j : J) → (k : K) → Ext.{w} (Y j) (Z k) q) (h : p + q = n) :
    finiteYonedaMatrixMul (-a) b h = -finiteYonedaMatrixMul a b h := by
  funext i k
  simp only [finiteYonedaMatrixMul, Pi.neg_apply, Ext.neg_comp, Finset.sum_neg_distrib]

/-- **Negating the second matrix negates the finite Yoneda product.**

The original additive inverses give $a\star(-b)=-(a\star b)$ at
the same natural degree $n$.

Source: derived here.
-/
theorem finiteYonedaMatrixMul_neg_right {p q n : ℕ}
    (a : (i : I) → (j : J) → Ext.{w} (X i) (Y j) p)
    (b : (j : J) → (k : K) → Ext.{w} (Y j) (Z k) q) (h : p + q = n) :
    finiteYonedaMatrixMul a (-b) h = -finiteYonedaMatrixMul a b h := by
  funext i k
  simp only [finiteYonedaMatrixMul, Pi.neg_apply, Ext.comp_neg, Finset.sum_neg_distrib]

/-- **The zero first matrix has zero native Yoneda product.**

Every summand is the original zero Ext class composed with its original
second factor.

Source: derived here.
-/
theorem finiteYonedaMatrixMul_zero_left {p q n : ℕ}
    (b : (j : J) → (k : K) → Ext.{w} (Y j) (Z k) q) (h : p + q = n) :
    finiteYonedaMatrixMul (0 : (i : I) → (j : J) → Ext.{w} (X i) (Y j) p) b h = 0 := by
  funext i k
  simp [finiteYonedaMatrixMul]

/-- **The zero second matrix has zero native Yoneda product.**

Every original first factor composes to zero when all target factors vanish.

Source: derived here.
-/
theorem finiteYonedaMatrixMul_zero_right {p q n : ℕ}
    (a : (i : I) → (j : J) → Ext.{w} (X i) (Y j) p) (h : p + q = n) :
    finiteYonedaMatrixMul a (0 : (j : J) → (k : K) → Ext.{w} (Y j) (Z k) q) h = 0 := by
  funext i k
  simp [finiteYonedaMatrixMul]

/-- **Three finite Yoneda matrices associate with their original degree equalities.**

For $p+q=pq$, $q+r=qr$ and $p+q+r=n$, $(a\star b)\star c$
equals $a\star(b\star c)$. The proof interchanges finite sums and uses
native Yoneda associativity, without commuting any Ext factors.

Source: derived here.
-/
theorem finiteYonedaMatrixMul_assoc {p q r pq qr n : ℕ}
    (a : (i : I) → (j : J) → Ext.{w} (X i) (Y j) p)
    (b : (j : J) → (k : K) → Ext.{w} (Y j) (Z k) q)
    (c : (k : K) → (l : L) → Ext.{w} (Z k) (T l) r)
    (hpq : p + q = pq) (hqr : q + r = qr) (hn : p + q + r = n) :
    finiteYonedaMatrixMul (finiteYonedaMatrixMul a b hpq) c (by omega) =
      finiteYonedaMatrixMul a (finiteYonedaMatrixMul b c hqr) (by omega) := by
  funext i l
  simp only [finiteYonedaMatrixMul, Ext.sum_comp, Ext.comp_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  exact Ext.comp_assoc (a i j) (b j k) (c k l) hpq hqr hn

end CategoryTheory.Ext
