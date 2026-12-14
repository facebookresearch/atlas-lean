/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.LDResidualGRM

/-!
# Tests for `WantedExt.Biology.LDResidualGRMWanted.ldResidual_orthogonal`

Fixture: six individuals and two markers with standardized genotype columns
`a = (1, 1, 1, -1, -1, -1)` and `e = (1, 1, -1, 1, -1, -1)`, positions `0` and `1000`,
and selected predecessors `P 0 = ∅`, `P 1 = {0}`. The Gram determinants are `1` (empty
predecessors) and `6` (the singleton), and the total residual variance is positive.

The theorem is applied at `j = 1` with constant coefficient `1`, giving orthogonality of
the residual to column `a`; both factors of that orthogonality are shown nonzero, and the
boundary case of empty predecessors is exercised at `j = 0`.

Source: A. Gusev et al., "Quantifying missing heritability at known GWAS loci", PLoS Genetics
9 (2013), e1003993, Methods sections "Variance-components model" and "Transformation by linear
regression (LD-residual)", https://doi.org/10.1371/journal.pgen.1003993.
-/

namespace DomainsTest.Biology.LDResidualGRM

open WantedExt.Biology.LDResidualGRMWanted
open Matrix MathlibExt.Biology.StatisticalGenetics

/-- First standardized genotype column: `(1, 1, 1, -1, -1, -1)`. -/
private def a : Fin 6 → ℝ := ![1, 1, 1, -1, -1, -1]

/-- Second standardized genotype column: `(1, 1, -1, 1, -1, -1)`. -/
private def e : Fin 6 → ℝ := ![1, 1, -1, 1, -1, -1]

/-- Two-marker genotype matrix with columns `a` and `e`. -/
private def Xtest : Matrix (Fin 6) (Fin 2) ℝ := fun i j => ![a i, e i] j

/-- Marker positions `0` and `1000`. -/
private def postest : Fin 2 → ℕ := ![0, 1000]

/-- Selected predecessors: none for marker `0`, marker `0` for marker `1`. -/
private def Ptest : Fin 2 → Finset (Fin 2) := fun j => if j = 1 then {0} else ∅

private theorem Xtest_zero (i : Fin 6) : Xtest i 0 = a i := by simp [Xtest]

private theorem Xtest_one (i : Fin 6) : Xtest i 1 = e i := by simp [Xtest]

private theorem hP1 : Ptest 1 = {0} := by simp [Ptest]

private theorem hXtest : LDScore.IsStandardized Xtest := by
  simp only [LDScore.IsStandardized, Fin.forall_fin_two]
  constructor
  · simp only [Xtest_zero]
    constructor
    · norm_num [a, Fin.sum_univ_six]
    · norm_num [a, Fin.sum_univ_six]
  · simp only [Xtest_one]
    constructor
    · norm_num [e, Fin.sum_univ_six]
    · norm_num [e, Fin.sum_univ_six]

private theorem hpostest : Monotone postest := by decide

private theorem hPtest : ∀ j k, k ∈ Ptest j → k < j ∧ postest j - postest k ≤ windowBp false := by
  rw [Fin.forall_fin_two]
  constructor
  · intro k hk
    simp [Ptest] at hk
  · intro k hk
    simp only [hP1, Finset.mem_singleton] at hk
    subst hk
    constructor
    · decide
    · norm_num [postest, windowBp]

private theorem hGram0 : IsUnit ((predecessorMatrix Xtest Ptest 0)ᵀ * predecessorMatrix Xtest Ptest 0).det := by
  have hI : IsEmpty ↥(Ptest 0) := Finset.instIsEmpty
  have hG : (predecessorMatrix Xtest Ptest 0)ᵀ * predecessorMatrix Xtest Ptest 0 = 1 := by
    ext u v
    exact (hI.false u).elim
  rw [hG, Matrix.det_one]
  exact isUnit_one

private theorem hdet1 : ((predecessorMatrix Xtest Ptest 1)ᵀ * predecessorMatrix Xtest Ptest 1).det = 6 := by
  have hcard : Fintype.card ↥(Ptest 1) = 1 := by simp [Ptest]
  rw [Matrix.det_eq_elem_of_card_eq_one hcard ⟨0, Finset.mem_singleton_self 0⟩]
  norm_num [Matrix.mul_apply, predecessorMatrix, Xtest_zero, a, Fin.sum_univ_six]

private theorem hGramtest : ∀ j, IsUnit ((predecessorMatrix Xtest Ptest j)ᵀ * predecessorMatrix Xtest Ptest j).det := by
  rw [Fin.forall_fin_two]
  constructor
  · exact hGram0
  · rw [hdet1]
    exact isUnit_iff_ne_zero.mpr (by norm_num)

private theorem hR0 : ldResidual Xtest Ptest 0 = fun i => Xtest i 0 := by
  have hI : IsEmpty ↥(Ptest 0) := Finset.instIsEmpty
  have hB : ∀ w : ↥(Ptest 0) → ℝ, predecessorMatrix Xtest Ptest 0 *ᵥ w = 0 := by
    intro w
    ext i
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro u _
    exact (hI.false u).elim
  simp only [ldResidual, hB, sub_zero]

private theorem hmean : Finset.univ.expect (fun i => Xtest i 0) = 0 := by
  have h0 : ∑ i, Xtest i 0 = 0 := by
    simp only [Xtest_zero]
    norm_num [a, Fin.sum_univ_six]
  simp [Finset.expect, h0]

private theorem hvar0 : empiricalVariance (fun i => Xtest i 0) = 1 := by
  have h2 : ∑ i, (Xtest i 0) ^ 2 = 6 := by
    simp only [Xtest_zero]
    norm_num [a, Fin.sum_univ_six]
  simp only [empiricalVariance, hmean, sub_zero]
  rw [Finset.expect, Finset.card_univ, Fintype.card_fin, h2]
  change ((6⁻¹ : ℚ≥0) : ℝ) * 6 = 1
  norm_num

private theorem hnonneg (v : Fin 6 → ℝ) : 0 ≤ empiricalVariance v := by
  simp only [empiricalVariance, Finset.expect]
  apply smul_nonneg
  · positivity
  · apply Finset.sum_nonneg
    intro i _
    positivity

private theorem hvar : 0 < totalResidualVariance Xtest Ptest := by
  have hT0 : empiricalVariance (ldResidual Xtest Ptest 0) = 1 := by
    rw [hR0]
    exact hvar0
  have hT1 : 0 ≤ empiricalVariance (ldResidual Xtest Ptest 1) := hnonneg _
  simp only [totalResidualVariance, Fin.sum_univ_two, hT0]
  linarith

private theorem orth_test : ldResidual Xtest Ptest 1 ⬝ᵥ (predecessorMatrix Xtest Ptest 1 *ᵥ fun _ => 1) = 0 :=
  ldResidual_orthogonal 6 2 (by norm_num) Xtest hXtest postest hpostest false Ptest hPtest hGramtest hvar 1 (fun _ => 1)

private theorem orth_empty : ldResidual Xtest Ptest 0 ⬝ᵥ (predecessorMatrix Xtest Ptest 0 *ᵥ fun _ => 1) = 0 :=
  ldResidual_orthogonal 6 2 (by norm_num) Xtest hXtest postest hpostest false Ptest hPtest hGramtest hvar 0 (fun _ => 1)

private theorem huniv1 : (Finset.univ : Finset ↥(Ptest 1)) = {⟨0, Finset.mem_singleton_self 0⟩} := by
  ext ⟨v, hv⟩
  simp only [Finset.mem_univ, Finset.mem_singleton]
  have hv0 : v = 0 := by simpa [Ptest] using hv
  subst hv0
  exact iff_of_true trivial rfl

private theorem hB1 : predecessorMatrix Xtest Ptest 1 *ᵥ (fun _ => 1) = a := by
  ext i
  simp only [Matrix.mulVec, dotProduct, huniv1, Finset.sum_singleton, predecessorMatrix,
    Matrix.submatrix_apply]
  change Xtest i 0 * 1 = a i
  rw [Xtest_zero, mul_one]

private theorem hBpt : ∀ (w : ↥(Ptest 1) → ℝ) (i : Fin 6),
    (predecessorMatrix Xtest Ptest 1 *ᵥ w) i = a i * w ⟨0, Finset.mem_singleton_self 0⟩ := by
  intro w i
  simp only [Matrix.mulVec, dotProduct, huniv1, Finset.sum_singleton, predecessorMatrix,
    Matrix.submatrix_apply]
  change Xtest i 0 * _ = a i * _
  rw [Xtest_zero]

private theorem orth_col : ldResidual Xtest Ptest 1 ⬝ᵥ a = 0 := by
  have h := orth_test
  rw [hB1] at h
  exact h

private theorem hsum13 : ldResidual Xtest Ptest 1 0 + ldResidual Xtest Ptest 1 3 = 2 := by
  have he0 : e 0 = 1 := by simp [e]
  have ha0 : a 0 = 1 := by simp [a]
  have he3 : e 3 = 1 := by simp [e]
  have ha3 : a 3 = -1 := by simp [a]
  simp only [ldResidual, Pi.sub_apply, hBpt, Xtest_one, he0, ha0, he3, ha3]
  ring

private theorem residual_ne_zero : ldResidual Xtest Ptest 1 ≠ 0 := by
  intro hcon
  have h0 := congrFun hcon 0
  have h3 := congrFun hcon 3
  simp only [Pi.zero_apply] at h0 h3
  have hsum := hsum13
  rw [h0, h3] at hsum
  norm_num at hsum

private theorem testvec_ne_zero : predecessorMatrix Xtest Ptest 1 *ᵥ (fun _ => 1) ≠ 0 := by
  rw [hB1]
  intro hcon
  have h0 := congrFun hcon 0
  simp only [Pi.zero_apply] at h0
  norm_num [a] at h0

/-- When the total residual variance is zero, the LD-residual GRM is the zero matrix. -/
example {N M : ℕ} (X : Matrix (Fin N) (Fin M) ℝ) (P : Fin M → Finset (Fin M))
    (h : totalResidualVariance X P = 0) : ldResidualGRM X P = 0 := by
  simp [ldResidualGRM, h]

end DomainsTest.Biology.LDResidualGRM
