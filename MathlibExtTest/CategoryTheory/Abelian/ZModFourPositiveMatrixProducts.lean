/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExtTest.CategoryTheory.Abelian.ZModFourPositiveYonedaProducts
public import MathlibExtTest.CategoryTheory.Abelian.ZModFourYonedaMatrixOrderTests
meta import Lean.Elab.Tactic.Omega

/-!
**Positive-by-positive Yoneda matrix products on the original nonflat residue pair.**

Let $R=\mathbb Z/4$, $k=\mathbb Z/2$ and $P=k\oplus k$. The original
positive matrix $A_n(a)$ has entries $\chi_n(a_{ij})$. The earned scalar
product formula and native finite Ext matrix multiplication give
$A_p(a)\circledast A_q(b)=A_{p+q+1}(ab)$ in degree $p+q+2$.

Both factors are positive Ext classes. The two matrix-unit orders give
different nonzero diagonal products; square-zero matrix units still have zero
matrix square although the original scalar degree-one unit has nonzero square.
Three original degree-one factors also detect order in degree three.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits CategoryTheory.Ext
open MathlibExtTest.ZModFourPeriodic MathlibExtTest.ZModFourYonedaMatrix
open MathlibExtTest.ZModFourPositiveYoneda
open scoped BigOperators

namespace MathlibExtTest.ZModFourPositiveMatrix

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

local notation "hB" => biproduct.isBilimit (fun _ : Fin 2 => residue)

/-- **The original positive Ext matrices multiply by the original coefficient product.**

For $p,q\ge0$ and $a,b\in M_2(k)$, the native product of
$A_p(a)$ and $A_q(b)$ is $A_{p+q+1}(ab)$ with its original finite sum
and the original natural degree $p+q+2$.

Source: derived here.
-/
theorem residueMatrixClass_comp_positive (p q : ℕ) (a b : Matrix (Fin 2) (Fin 2) k) :
    (residueMatrixClass p a).comp (residueMatrixClass q b)
        (show (p + 1) + (q + 1) = p + q + 2 by omega) =
      residueMatrixClass (p + q + 1) (a * b) := by
  apply finiteBiproductMatrix_ext hB hB (p + q + 2)
  intro i l
  rw [finiteBiproductMatrixAddEquiv_comp hB hB hB, residueMatrixClass_entry]
  simp only [residueMatrixClass_entry, positiveClass_comp_positiveClass]
  rw [Matrix.mul_apply]
  exact (map_sum (positiveClassMap (p + q + 1))
    (fun j : Fin 2 => a i j * b j l) Finset.univ).symm

/-- **The first original positive matrix-unit order gives the first diagonal.**

For every $p,q\ge0$, $A_p(E_{12})\circledast A_q(E_{21})$
is the original nonzero class $A_{p+q+1}(E_{11})$.

Source: derived here.
-/
theorem positive_matrix_unit_forward (p q : ℕ) :
    (residueMatrixClass p e12).comp (residueMatrixClass q e21)
        (show (p + 1) + (q + 1) = p + q + 2 by omega) =
      residueMatrixClass (p + q + 1) e11 := by
  rw [residueMatrixClass_comp_positive, e12_mul_e21]

/-- **The reversed original positive matrix-unit order gives the second diagonal.**

For every $p,q\ge0$, $A_p(E_{21})\circledast A_q(E_{12})$
is the original nonzero class $A_{p+q+1}(E_{22})$.

Source: derived here.
-/
theorem positive_matrix_unit_reverse (p q : ℕ) :
    (residueMatrixClass p e21).comp (residueMatrixClass q e12)
        (show (p + 1) + (q + 1) = p + q + 2 by omega) =
      residueMatrixClass (p + q + 1) e22 := by
  rw [residueMatrixClass_comp_positive, e21_mul_e12]

/-- **Both-positive Ext factors retain genuine noncommuting matrix order.**

The first and reversed matrix-unit products are unequal in every original
degree $p+q+2$, because their original diagonal coefficient entries differ.

Source: derived here.
-/
theorem both_positive_matrix_orders_differ (p q : ℕ) :
    (residueMatrixClass p e12).comp (residueMatrixClass q e21)
        (show (p + 1) + (q + 1) = p + q + 2 by omega) ≠
      (residueMatrixClass p e21).comp (residueMatrixClass q e12)
        (show (p + 1) + (q + 1) = p + q + 2 by omega) := by
  rw [positive_matrix_unit_forward, positive_matrix_unit_reverse]
  intro h
  exact e11_ne_e22 (residueMatrixClass_injective (p + q + 1) h)

/-- **The first original both-positive matrix product is nonzero.**

The original first diagonal periodic unit detects its class in every
degree $p+q+2$.

Source: derived here.
-/
theorem both_positive_forward_nonzero (p q : ℕ) :
    (residueMatrixClass p e12).comp (residueMatrixClass q e21)
        (show (p + 1) + (q + 1) = p + q + 2 by omega) ≠ 0 := by
  rw [positive_matrix_unit_forward]
  exact positive_first_diagonal_nonzero (p + q + 1)

/-- **Two positive classes on the same upper matrix unit have zero product.**

For every $p,q\ge0$, the original coefficient equation $E_{12}^2=0$
gives $A_p(E_{12})\circledast A_q(E_{12})=0$.

Source: derived here.
-/
theorem both_positive_upper_zero (p q : ℕ) :
    (residueMatrixClass p e12).comp (residueMatrixClass q e12)
        (show (p + 1) + (q + 1) = p + q + 2 by omega) = 0 := by
  rw [residueMatrixClass_comp_positive, e12_sq_zero, residueMatrixClass_zero]

/-- **Three original degree-one matrix factors retain the forward order.**

The product $A_0(E_{12})\circledast A_0(E_{21})\circledast A_0(E_{12})$
is the original degree-three class $A_2(E_{12})$.

Source: derived here.
-/
theorem three_positive_forward :
    ((residueMatrixClass 0 e12).comp (residueMatrixClass 0 e21) rfl).comp
      (residueMatrixClass 0 e12) rfl = residueMatrixClass 2 e12 := by
  rw [positive_matrix_unit_forward, residueMatrixClass_comp_positive,
    show e11 * e12 = e12 from by decide]

/-- **Changing the first two original degree-one matrix factors kills the triple product.**

The product $A_0(E_{21})\circledast A_0(E_{12})\circledast A_0(E_{12})$
vanishes in the original degree-three Ext group.

Source: derived here.
-/
theorem three_positive_reverse_zero :
    ((residueMatrixClass 0 e21).comp (residueMatrixClass 0 e12) rfl).comp
      (residueMatrixClass 0 e12) rfl = 0 := by
  rw [positive_matrix_unit_reverse, residueMatrixClass_comp_positive,
    show e22 * e12 = 0 from by decide, residueMatrixClass_zero]

/-- **The original forward positive triple product is nonzero.**

For $R=\mathbb Z/4$, $k=\mathbb Z/2$ and $P=k\oplus k$, let
$E_{12},E_{21}\in M_2(k)$ be the original matrix units and let
$A_n(a)\in\operatorname{Ext}^{n+1}_R(P,P)$ be the original positive
matrix class. The native ordered triple satisfies
$A_0(E_{12})\circledast A_0(E_{21})\circledast A_0(E_{12})=A_2(E_{12})\ne0$
in degree three, independently of the zero reversed product.

Source: derived here.
-/
theorem three_positive_forward_nonzero :
    ((residueMatrixClass 0 e12).comp (residueMatrixClass 0 e21) rfl).comp
      (residueMatrixClass 0 e12) rfl ≠ 0 := by
  rw [three_positive_forward]
  intro h
  exact e12_ne_zero ((residueMatrixClass_eq_zero_iff 2 e12).1 h)

end MathlibExtTest.ZModFourPositiveMatrix
