/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Algebra.Group.Equiv.Basic

/-!
**Native Ext components of finite source and coefficient biproducts.**

Let $C$ be abelian with the stated Ext universe, $X_i,Y_j$ finite families,
and $B_X,B_Y$ their actual supplied bilimit bicones. The native Ext
biproduct readers give the additive matrix identification
$\operatorname{Ext}^n(B_X,B_Y)\simeq_+\prod_i\prod_j\operatorname{Ext}^n(X_i,Y_j)$.

The first index is the source index and the second is the coefficient target
index. Each entry uses native Yoneda pullback by $\iota_i$ and postcomposition
by $\pi_j$. Reconstruction uses the original projections and inclusions and
finite sums; no replacement Ext model or comparison Iso is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open scoped BigOperators

namespace CategoryTheory.Ext

universe uC vC w uI uJ

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasExt.{w} C]
  {I : Type uI} [Fintype I] {J : Type uJ} [Fintype J]
  {X : I → C} {Y : J → C} {BX : Bicone X} {BY : Bicone Y}
  (hX : BX.IsBilimit) (hY : BY.IsBilimit)

/-- **Matrix reader formed from the two original native Ext biproduct readers.**

For natural degree $n$, first apply the native source-biproduct reader,
then the native target-biproduct reader in each source component. The result
is the original source-index-first Ext matrix.

Source: derived here.
-/
def finiteBiproductMatrixAddEquiv (n : ℕ) :
    Ext.{w} BX.pt BY.pt n ≃+ ((i : I) → (j : J) → Ext.{w} (X i) (Y j) n) :=
  (Ext.biproductAddEquiv hX BY.pt n).trans
    (AddEquiv.piCongrRight (fun i => Ext.addEquivBiproduct (X i) hY n))

/-- **Original Yoneda source and coefficient maps read each matrix entry.**

For $e\in\operatorname{Ext}^n(B_X,B_Y)$, its $(i,j)$ entry is the
native pullback along $\iota_i$ followed by native postcomposition along $\pi_j$.

Source: derived here.
-/
theorem finiteBiproductMatrixAddEquiv_apply (n : ℕ) (e : Ext.{w} BX.pt BY.pt n) (i : I) (j : J) :
    finiteBiproductMatrixAddEquiv hX hY n e i j =
      ((Ext.mk₀ (BX.ι i)).comp e (zero_add n)).comp (Ext.mk₀ (BY.π j)) (add_zero n) := rfl

/-- **Native reconstruction from a finite Ext matrix.**

For entries $a_{ij}\in\operatorname{Ext}^n(X_i,Y_j)$, reconstruction
first pulls each entry back along the original source projection and then
postcomposes by the original target inclusion, summing over the two indices.

Source: derived here.
-/
theorem finiteBiproductMatrixAddEquiv_symm_apply (n : ℕ)
    (a : (i : I) → (j : J) → Ext.{w} (X i) (Y j) n) :
    (finiteBiproductMatrixAddEquiv hX hY n).symm a =
      ∑ i : I, (Ext.mk₀ (BX.π i)).comp
        (∑ j : J, (a i j).comp (Ext.mk₀ (BY.ι j)) (add_zero n)) (zero_add n) := rfl

/-- **Equality of original Ext classes is detected by all finite matrix entries.**

If every original source/coefficient entry of two classes agrees, the native
matrix reader identifies the original classes themselves.

Source: derived here.
-/
theorem finiteBiproductMatrix_ext (n : ℕ) {e f : Ext.{w} BX.pt BY.pt n}
    (h : ∀ i j, finiteBiproductMatrixAddEquiv hX hY n e i j =
      finiteBiproductMatrixAddEquiv hX hY n f i j) : e = f := by
  apply (finiteBiproductMatrixAddEquiv hX hY n).injective
  funext i j
  exact h i j

/-- **Reconstructing the original matrix entries gives the original Ext class.**

The native matrix reconstruction followed by the original matrix reader
recovers every finite Ext matrix.

Source: derived here.
-/
theorem finiteBiproductMatrix_reconstruct (n : ℕ)
    (a : (i : I) → (j : J) → Ext.{w} (X i) (Y j) n) :
    finiteBiproductMatrixAddEquiv hX hY n
      ((finiteBiproductMatrixAddEquiv hX hY n).symm a) = a :=
  (finiteBiproductMatrixAddEquiv hX hY n).apply_symm_apply a

end CategoryTheory.Ext
