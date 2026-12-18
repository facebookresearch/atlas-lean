/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Authors: @toskua and Codex
module

public import MathlibExtTest.CategoryTheory.Abelian.ZModFourYonedaMatrixActions
public import MathlibExt.CategoryTheory.Abelian.Ext.FiniteBiproductCoefficientNatIso
public import MathlibExt.CategoryTheory.Abelian.Ext.FiniteBiproductMatrixEntries

/-!
**Noncommuting original coefficient maps detected in every positive Ext degree.**

Let $R=\mathbb Z/4$, $k=\mathbb Z/2$ and $P=k\oplus k$ with
the original reduction action. The matrix units $E_{12},E_{21}\in M_2(k)$
are square-zero, but their two ordered products are the different nonzero
diagonal units $E_{11}$ and $E_{22}$. The original arrows $U(E_{ij})$
therefore do not commute.

The native periodic classes detect these two products in every degree
$n+1$: $A_n(E_{12})$ postcomposed by $U(E_{21})$ is $A_n(E_{11})$,
whereas reversing the two matrix roles gives $A_n(E_{22})$. Source pullback
retains the reverse action order. The swap matrix gives an independent
nonidentity two-sided transport and a round trip. All positive classes are
constructed from the original nonflat residue model, without a flatness premise.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.Ext
open MathlibExtTest.ZModFourPeriodic

namespace MathlibExtTest.ZModFourYonedaMatrix

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

local notation "B" => biproduct.bicone (fun _ : Fin 2 => residue)
local notation "hB" => biproduct.isBilimit (fun _ : Fin 2 => residue)

/-- **The first diagonal coefficient unit.**

$E_{11}\in M_2(k)$ has the original residue unit at zero-based position
$(0,0)$ and zero in every other coefficient position.

Source: derived here.
-/
def e11 : Matrix (Fin 2) (Fin 2) k := Matrix.single 0 0 1

/-- **The upper coefficient unit.**

$E_{12}\in M_2(k)$ has the original residue unit at zero-based position
$(0,1)$ and zero in every other coefficient position.

Source: derived here.
-/
def e12 : Matrix (Fin 2) (Fin 2) k := Matrix.single 0 1 1

/-- **The lower coefficient unit.**

$E_{21}\in M_2(k)$ has the original residue unit at zero-based position
$(1,0)$ and zero in every other coefficient position.

Source: derived here.
-/
def e21 : Matrix (Fin 2) (Fin 2) k := Matrix.single 1 0 1

/-- **The second diagonal coefficient unit.**

$E_{22}\in M_2(k)$ has the original residue unit at zero-based position
$(1,1)$ and zero in every other coefficient position.

Source: derived here.
-/
def e22 : Matrix (Fin 2) (Fin 2) k := Matrix.single 1 1 1

/-- **The coefficient swap matrix.**

$S=E_{12}+E_{21}$ exchanges the two original residue summands of $P$.

Source: derived here.
-/
def swap : Matrix (Fin 2) (Fin 2) k := e12 + e21

/-- **The first ordered product is the first diagonal unit.**

In $M_2(k)$, the original multiplication gives $E_{12}E_{21}=E_{11}$.

Source: derived here.
-/
theorem e12_mul_e21 : e12 * e21 = e11 := by decide

/-- **The reversed ordered product is the second diagonal unit.**

In $M_2(k)$, the original multiplication gives $E_{21}E_{12}=E_{22}$.

Source: derived here.
-/
theorem e21_mul_e12 : e21 * e12 = e22 := by decide

/-- **The upper coefficient unit is square-zero.**

The original matrix multiplication gives $E_{12}^2=0$.

Source: derived here.
-/
theorem e12_sq_zero : e12 * e12 = 0 := by decide

/-- **The lower coefficient unit is square-zero.**

The original matrix multiplication gives $E_{21}^2=0$.

Source: derived here.
-/
theorem e21_sq_zero : e21 * e21 = 0 := by decide

/-- **The two original diagonal units differ.**

The first and second coefficient positions distinguish $E_{11}$ and $E_{22}$.

Source: derived here.
-/
theorem e11_ne_e22 : e11 ≠ e22 := by decide

/-- **The upper coefficient unit is nonzero.**

The original $(0,1)$ entry detects the residue unit in $E_{12}$.

Source: derived here.
-/
theorem e12_ne_zero : e12 ≠ 0 := by decide

/-- **The lower coefficient unit is nonzero.**

The original $(1,0)$ entry detects the residue unit in $E_{21}$.

Source: derived here.
-/
theorem e21_ne_zero : e21 ≠ 0 := by decide

/-- **The first ordered endomorphism product is the first original diagonal action.**

On the original residue pair, $U(E_{12});U(E_{21})=U(E_{11})$.

Source: derived here.
-/
theorem original_arrows_forward :
    residueMatrixArrow e12 ≫ residueMatrixArrow e21 = residueMatrixArrow e11 := by
  rw [residueMatrixArrow_comp, e12_mul_e21]

/-- **The reversed endomorphism product is the second original diagonal action.**

On the original residue pair, $U(E_{21});U(E_{12})=U(E_{22})$.

Source: derived here.
-/
theorem original_arrows_reverse :
    residueMatrixArrow e21 ≫ residueMatrixArrow e12 = residueMatrixArrow e22 := by
  rw [residueMatrixArrow_comp, e21_mul_e12]

/-- **The original nonzero square-zero coefficient maps do not commute.**

Their two ordered products act on different residue summands, so they
are unequal as original endomorphisms of $P$.

Source: derived here.
-/
theorem original_arrows_do_not_commute :
    residueMatrixArrow e12 ≫ residueMatrixArrow e21 ≠
      residueMatrixArrow e21 ≫ residueMatrixArrow e12 := by
  rw [original_arrows_forward, original_arrows_reverse]
  intro h
  exact e11_ne_e22 (residueMatrixArrow_injective h)

/-- **The original upper coefficient arrow is square-zero.**

$U(E_{12});U(E_{12})=0$ on the original two-copy residue object.

Source: derived here.
-/
theorem original_upper_arrow_square_zero :
    residueMatrixArrow e12 ≫ residueMatrixArrow e12 = 0 := by
  rw [residueMatrixArrow_comp, e12_sq_zero, residueMatrixArrow_zero]

/-- **The original lower coefficient arrow is square-zero.**

$U(E_{21});U(E_{21})=0$ on the original two-copy residue object.

Source: derived here.
-/
theorem original_lower_arrow_square_zero :
    residueMatrixArrow e21 ≫ residueMatrixArrow e21 = 0 := by
  rw [residueMatrixArrow_comp, e21_sq_zero, residueMatrixArrow_zero]

/-- **The original upper coefficient arrow is nonzero.**

The native source and target projections detect its original unit entry.

Source: derived here.
-/
theorem original_upper_arrow_nonzero : residueMatrixArrow e12 ≠ 0 := by
  intro h
  exact e12_ne_zero (residueMatrixArrow_injective (h.trans residueMatrixArrow_zero.symm))

/-- **The upper positive matrix is the original single-entry Ext embedding.**

For every $n\ge0$, $A_n(E_{12})$ is the original class
$(\iota_1)_*(\pi_0)^*\chi_n(1)$, using zero-based source and target
indices in the native residue-pair bicone.

Source: derived here.
-/
theorem positive_upper_original_single_entry (n : ℕ) :
    residueMatrixClass n e12 =
      finiteBiproductEntry (BX := B) (BY := B) 0 1 (positiveClass n 1) := by
  apply finiteBiproductMatrix_ext hB hB (n + 1)
  intro i j
  rw [residueMatrixClass_entry]
  by_cases hi : i = (0 : Fin 2)
  · subst i
    by_cases hj : j = (1 : Fin 2)
    · subst j
      rw [finiteBiproductEntry_apply_self]
      simp only [e12, Matrix.single_apply_same]
    · rw [finiteBiproductEntry_apply_of_column_ne hB hB 0 1 (positiveClass n 1)
        0 j hj.symm]
      simp [e12, Matrix.single, hj, eq_comm, positiveClass_zero]
  · rw [finiteBiproductEntry_apply_of_row_ne hB hB 0 1 (positiveClass n 1) i j hi]
    simp [e12, Matrix.single, hi, eq_comm, positiveClass_zero]

/-- **The forward coefficient product gives the first diagonal positive Ext class.**

For every $n\ge0$, $U(E_{21})_*A_n(E_{12})=A_n(E_{11})$ in
the original degree $n+1$.

Source: derived here.
-/
theorem positive_matrix_forward (n : ℕ) :
    (residueMatrixClass n e12).comp (Ext.mk₀ (residueMatrixArrow e21)) (add_zero (n + 1)) =
      residueMatrixClass n e11 := by
  rw [residueMatrixClass_postcomp, e12_mul_e21]

/-- **The reversed coefficient product gives the second diagonal positive Ext class.**

For every $n\ge0$, $U(E_{12})_*A_n(E_{21})=A_n(E_{22})$ in
the original degree $n+1$.

Source: derived here.
-/
theorem positive_matrix_reverse (n : ℕ) :
    (residueMatrixClass n e21).comp (Ext.mk₀ (residueMatrixArrow e12)) (add_zero (n + 1)) =
      residueMatrixClass n e22 := by
  rw [residueMatrixClass_postcomp, e21_mul_e12]

/-- **Every positive degree distinguishes the two original ordered coefficient products.**

The original periodic entry maps detect that $A_n(E_{11})$ and
$A_n(E_{22})$ are different Ext classes.

Source: derived here.
-/
theorem positive_matrix_products_differ (n : ℕ) :
    (residueMatrixClass n e12).comp (Ext.mk₀ (residueMatrixArrow e21)) (add_zero (n + 1)) ≠
      (residueMatrixClass n e21).comp (Ext.mk₀ (residueMatrixArrow e12)) (add_zero (n + 1)) := by
  rw [positive_matrix_forward, positive_matrix_reverse]
  intro h
  exact e11_ne_e22 (residueMatrixClass_injective n h)

/-- **The first original diagonal positive Ext class is nonzero in every degree.**

The original $(0,0)$ periodic unit detects $A_n(E_{11})\ne0$.

Source: derived here.
-/
theorem positive_first_diagonal_nonzero (n : ℕ) : residueMatrixClass n e11 ≠ 0 :=
  residueMatrixClass_ne_zero_of_entry n e11 0 0 (by decide)

/-- **The second original diagonal positive Ext class is nonzero in every degree.**

The original $(1,1)$ periodic unit detects $A_n(E_{22})\ne0$.

Source: derived here.
-/
theorem positive_second_diagonal_nonzero (n : ℕ) : residueMatrixClass n e22 ≠ 0 :=
  residueMatrixClass_ne_zero_of_entry n e22 1 1 (by decide)

/-- **The square-zero upper target action kills the original upper positive Ext matrix.**

For every $n\ge0$, $U(E_{12})_*A_n(E_{12})=0$.

Source: derived here.
-/
theorem positive_upper_target_zero (n : ℕ) :
    (residueMatrixClass n e12).comp (Ext.mk₀ (residueMatrixArrow e12)) (add_zero (n + 1)) = 0 := by
  rw [residueMatrixClass_postcomp, e12_sq_zero, residueMatrixClass_zero]

/-- **The square-zero lower target action kills the original lower positive Ext matrix.**

For every $n\ge0$, $U(E_{21})_*A_n(E_{21})=0$.

Source: derived here.
-/
theorem positive_lower_target_zero (n : ℕ) :
    (residueMatrixClass n e21).comp (Ext.mk₀ (residueMatrixArrow e21)) (add_zero (n + 1)) = 0 := by
  rw [residueMatrixClass_postcomp, e21_sq_zero, residueMatrixClass_zero]

/-- **Source pullback detects the original reversed matrix order.**

For every $n\ge0$, $U(E_{21})^*A_n(E_{12})=A_n(E_{22})$.

Source: derived here.
-/
theorem positive_source_reverse (n : ℕ) :
    (Ext.mk₀ (residueMatrixArrow e21)).comp (residueMatrixClass n e12) (zero_add (n + 1)) =
      residueMatrixClass n e22 := by
  rw [residueMatrixClass_precomp, e21_mul_e12]

/-- **The opposite source pullback detects the original first diagonal order.**

For every $n\ge0$, $U(E_{12})^*A_n(E_{21})=A_n(E_{11})$.

Source: derived here.
-/
theorem positive_source_forward (n : ℕ) :
    (Ext.mk₀ (residueMatrixArrow e12)).comp (residueMatrixClass n e21) (zero_add (n + 1)) =
      residueMatrixClass n e11 := by
  rw [residueMatrixClass_precomp, e12_mul_e21]

/-- **The two-sided swap changes the original upper positive Ext matrix to the lower one.**

For every $n\ge0$, $U(S)_*U(S)^*A_n(E_{12})=A_n(E_{21})$.

Source: derived here.
-/
theorem positive_two_sided_swap (n : ℕ) :
    ((Ext.mk₀ (residueMatrixArrow swap)).comp (residueMatrixClass n e12)
        (zero_add (n + 1))).comp (Ext.mk₀ (residueMatrixArrow swap)) (add_zero (n + 1)) =
      residueMatrixClass n e21 := by
  rw [residueMatrixClass_two_sided, show (swap * e12) * swap = e21 from by decide]

/-- **Two original swap target maps give a positive Ext round trip.**

For every $n\ge0$, postcomposing $A_n(E_{12})$ twice by $U(S)$
recovers the original class.

Source: derived here.
-/
theorem positive_target_swap_round_trip (n : ℕ) :
    ((residueMatrixClass n e12).comp (Ext.mk₀ (residueMatrixArrow swap))
        (add_zero (n + 1))).comp (Ext.mk₀ (residueMatrixArrow swap)) (add_zero (n + 1)) =
      residueMatrixClass n e12 := by
  rw [residueMatrixClass_postcomp_twice,
    show (e12 * swap) * swap = e12 from by decide]

/-- **The genuine coefficient-natural source reader detects every positive matrix entry.**

Reading $A_n(a)$ through the constructed source natural isomorphism,
then projecting to the original $j$th coefficient summand, gives
$\chi_n(a_{ij})$.

Source: derived here.
-/
theorem positive_matrix_natural_row_entry (n : ℕ) (a : Matrix (Fin 2) (Fin 2) k)
    (i j : Fin 2) :
    ((((finiteBiproductSourceExtNatIso hB (n + 1)).hom.app residuePair).hom
        (ULift.up (residueMatrixClass n a))) i).comp (Ext.mk₀ (B.π j)) (add_zero (n + 1)) =
      positiveClass n (a i j) := by
  simpa only [finiteBiproductSourceExtNatIso_hom_apply, ULift.down_up,
    finiteBiproductMatrixAddEquiv_apply] using residueMatrixClass_entry n a i j

/-- **Positive Ext detects noncommutative products on the original nonflat residue model.**

The same original $R$-module $k$ is nonflat, while $A_n(E_{11})$
is nonzero in every positive degree. The matrix calculation therefore
uses no flatness assumption on its actual coefficient model.

Source: derived here.
-/
theorem positive_matrix_on_nonflat_residue (n : ℕ) :
    ¬ Module.Flat R residue ∧ residueMatrixClass n e11 ≠ 0 :=
  ⟨residue_not_flat, positive_first_diagonal_nonzero n⟩

end MathlibExtTest.ZModFourYonedaMatrix
