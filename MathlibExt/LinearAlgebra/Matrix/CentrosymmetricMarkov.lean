/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.Centrosymmetric
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.RateMatrix
public import Mathlib.LinearAlgebra.Matrix.Stochastic
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Semigroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Centrosymmetric substitution matrices in Fourier coordinates

The positive block uses one coordinate per complementary pair. The negative block is indexed
as in the generalized Fourier matrix of Ardiyansyah, Kosta and Roca-Lacostena: reverse both
of its indices before applying `Matrix.Centrosymmetric.ofBlocks`. A transition from the upper
half into the lower half is always off the diagonal of the full matrix, even if the local
indices agree.
-/

@[expose] public section

namespace Matrix.Centrosymmetric

open Matrix ProbabilityTheory

variable {n : ℕ}

/-- For real square blocks `U,V` of size `n`, reconstruct the matrix on the `2n` letters
using the source's negative-block ordering: the aligned negative block is `J V J`.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, proof of Lemma 5.7. -/
noncomputable def substitutionMatrix (U V : Matrix (Fin n) (Fin n) ℝ) :=
  ofBlocks U (V.submatrix Fin.rev Fin.rev)

private theorem upper_sum (U V : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j, substitutionMatrix U V (.inl i) j = ∑ j, U i j := by
  rw [Fintype.sum_sum_type]
  have reindex (f : Fin n → ℝ) : (∑ j : Fin n, f j.rev) = ∑ j, f j := Equiv.sum_comp Fin.revPerm f
  change (∑ j, (U i j + V i.rev j.rev) / 2) +
    (∑ j : Fin n, (fun k : Fin n => (U i k - V i.rev k.rev) / 2) j.rev) = _
  rw [reindex (fun k : Fin n => (U i k - V i.rev k.rev) / 2), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem lower_sum (U V : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∑ j, substitutionMatrix U V (.inr i) j = ∑ j, U i.rev j := by
  rw [← upper_sum U V i.rev, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [substitutionMatrix, ofBlocks, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, submatrix_apply, Fin.rev_rev]
  have hp := Equiv.sum_comp Fin.revPerm (fun k : Fin n => (U i.rev k + V i k.rev) / 2)
  have hm := Equiv.sum_comp Fin.revPerm (fun k : Fin n => (U i.rev k - V i k.rev) / 2)
  simp only [Fin.revPerm_apply, Fin.rev_rev] at hp hm
  linarith

/-- For real Fourier blocks `U,V` of size `n` in the source's ordering, the reconstructed
matrix is a rate matrix exactly when `U` is a rate matrix, `U + J V J` is nonnegative off
the diagonal, and `U J - J V` is nonnegative at every entry, including equal local indices.
Sources: derived from the inverse block formula in Ardiyansyah, Kosta and Roca-Lacostena,
arXiv:2202.05889v2, Lemma 5.7; the cross-half test here is unrestricted. -/
theorem isRateMatrix_iff (U V : Matrix (Fin n) (Fin n) ℝ) :
    IsRateMatrix (substitutionMatrix U V) ↔ IsRateMatrix U ∧
      (∀ i j, i ≠ j → 0 ≤ U i j + V i.rev j.rev) ∧
      (∀ i j, 0 ≤ U i j.rev - V i.rev j) := by
  constructor
  · intro h
    have hA (i j : Fin n) (hne : i ≠ j) : 0 ≤ (U i j + V i.rev j.rev) / 2 := by
      simpa [substitutionMatrix, ofBlocks] using
        h.nonneg_of_ne (i := Sum.inl i) (j := Sum.inl j) (fun e => hne (Sum.inl.inj e))
    have hB (i j : Fin n) : 0 ≤ (U i j.rev - V i.rev j) / 2 := by
      simpa [substitutionMatrix, ofBlocks] using
        h.nonneg_of_ne (i := Sum.inl i) (j := Sum.inr j) (by simp)
    refine ⟨⟨?_, fun i => (upper_sum U V i) ▸ h.sum_row (.inl i)⟩, ?_, ?_⟩
    · intro i j hn
      have ha := hA i j hn
      have hb := hB i j.rev
      simp only [Fin.rev_rev] at hb
      linarith
    · intro i j hn
      linarith [hA i j hn]
    · intro i j
      linarith [hB i j]
  · rintro ⟨hU, hA, hB⟩
    constructor
    · intro i j hn
      rcases i with i | i <;> rcases j with j | j <;>
        simp only [substitutionMatrix, ofBlocks, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
          fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, submatrix_apply, Fin.rev_rev]
      · exact div_nonneg (hA i j (fun h => hn (congrArg Sum.inl h))) (by norm_num)
      · exact div_nonneg (hB i j) (by norm_num)
      · simpa using div_nonneg (hB i.rev j.rev) (by norm_num : (0 : ℝ) ≤ 2)
      · apply div_nonneg _ (by norm_num)
        simpa using hA i.rev j.rev (fun h => hn (congrArg Sum.inr (Fin.rev_injective h)))
    · rintro (i | i)
      · rw [upper_sum, hU.sum_row]
      · rw [lower_sum, hU.sum_row]

/-- For real Fourier blocks `U,V` of size `n` in the source's ordering, the reconstructed
matrix is stochastic exactly when `U` is stochastic and both `U + J V J` and `U J - J V`
are entrywise nonnegative.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Lemma 5.7(2). -/
theorem rowStochastic_iff (U V : Matrix (Fin n) (Fin n) ℝ) :
    substitutionMatrix U V ∈ rowStochastic ℝ _ ↔ U ∈ rowStochastic ℝ _ ∧
      (∀ i j, 0 ≤ U i j + V i.rev j.rev) ∧ (∀ i j, 0 ≤ U i j.rev - V i.rev j) := by
  simp only [mem_rowStochastic_iff_sum]
  constructor
  · rintro ⟨h, hs⟩
    have hA (i j : Fin n) : 0 ≤ (U i j + V i.rev j.rev) / 2 := by
      simpa [substitutionMatrix, ofBlocks] using h (.inl i) (.inl j)
    have hB (i j : Fin n) : 0 ≤ (U i j.rev - V i.rev j) / 2 := by
      simpa [substitutionMatrix, ofBlocks] using h (.inl i) (.inr j)
    refine ⟨⟨?_, fun i => (upper_sum U V i) ▸ hs (.inl i)⟩, ?_, ?_⟩
    · intro i j
      have hb := hB i j.rev
      simp only [Fin.rev_rev] at hb
      linarith [hA i j]
    · intro i j
      linarith [hA i j]
    · intro i j
      linarith [hB i j]
  · rintro ⟨⟨_, hs⟩, hA, hB⟩
    constructor
    · rintro (i | i) (j | j) <;>
        simp only [substitutionMatrix, ofBlocks, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
          fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, submatrix_apply, Fin.rev_rev]
      · exact div_nonneg (hA i j) (by norm_num)
      · exact div_nonneg (hB i j) (by norm_num)
      · simpa using div_nonneg (hB i.rev j.rev) (by norm_num : (0 : ℝ) ≤ 2)
      · simpa using div_nonneg (hA i.rev j.rev) (by norm_num : (0 : ℝ) ≤ 2)
    · rintro (i | i)
      · rw [upper_sum, hs]
      · rw [lower_sum, hs]

/-- With `U = 0` and `V = E₂₁` of size two (one-based indices), `U` is a rate matrix and
all the diagonal and unequal-index tests printed in Lemma 5.7(3) hold. Nevertheless the
reconstructed matrix has entry `(1,3) = -1/2`, so it is not a rate matrix.
Sources: counterexample derived here to Ardiyansyah, Kosta and Roca-Lacostena,
arXiv:2202.05889v2, Lemma 5.7(3). -/
theorem missing_cross_entry :
    let U : Matrix (Fin 2) (Fin 2) ℝ := 0
    let V : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 1, 0]
    IsRateMatrix U ∧ (∀ i, U i i + V i.rev i.rev ≤ 0) ∧
      (∀ i j, i ≠ j → 0 ≤ U i j + V i.rev j.rev ∧ 0 ≤ U i j.rev - V i.rev j) ∧
      substitutionMatrix U V (.inl 0) (.inr 0) = -(1 / 2) ∧
      ¬ IsRateMatrix (substitutionMatrix U V) := by
  dsimp only
  refine ⟨⟨by simp, by simp⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [Fin.rev]
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Fin.rev]
  · norm_num [substitutionMatrix, ofBlocks, Fin.rev]
  · intro h
    have h' := h.nonneg_of_ne (i := Sum.inl 0) (j := Sum.inr 0) (by simp)
    norm_num [substitutionMatrix, ofBlocks, Fin.rev] at h'

private theorem odd_sum (M : Matrix ((Fin n ⊕ Unit) ⊕ Fin n) ((Fin n ⊕ Unit) ⊕ Fin n) ℝ)
    (i : Fin n ⊕ Unit) : ∑ j, oddPositive M i j = ∑ j, M (.inl i) j := by
  have h := Equiv.sum_comp Fin.revPerm (fun a : Fin n => M (.inl i) (.inr a))
  simp only [Fin.revPerm_apply] at h
  simp [Fintype.sum_sum_type, oddPositive, Finset.sum_add_distrib, h, add_right_comm]

/-- For any real row-stochastic matrix of order `2n+1`, aggregating reflected columns in each
representative row, including the center row, gives a row-stochastic matrix of size `n+1`.
Under reversal symmetry this is the positive Fourier block.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Lemma 5.6;
the inheritance proof without symmetry for the row aggregation is derived here. -/
theorem oddPositive_rowStochastic (M : Matrix ((Fin n ⊕ Unit) ⊕ Fin n) ((Fin n ⊕ Unit) ⊕ Fin n) ℝ)
    (h : M ∈ rowStochastic ℝ _) : oddPositive M ∈ rowStochastic ℝ _ := by
  obtain ⟨hp, hs⟩ := mem_rowStochastic_iff_sum.mp h
  refine mem_rowStochastic_iff_sum.mpr ⟨?_, fun i => (odd_sum M i).trans (hs _)⟩
  rintro i (j | ⟨⟩)
  · exact add_nonneg (hp _ _) (hp _ _)
  · exact hp _ _

/-- For any real rate matrix of order `2n+1`, aggregating reflected columns in each
representative row, including the center row, gives a rate matrix of size `n+1`.
Under reversal symmetry this is the positive Fourier block.
Sources: Ardiyansyah, Kosta and Roca-Lacostena, arXiv:2202.05889v2, Lemma 5.6;
the inheritance proof without symmetry for the row aggregation is derived here. -/
theorem oddPositive_isRateMatrix (M : Matrix ((Fin n ⊕ Unit) ⊕ Fin n) ((Fin n ⊕ Unit) ⊕ Fin n) ℝ)
    (h : IsRateMatrix M) : IsRateMatrix (oddPositive M) := by
  refine ⟨?_, fun i => (odd_sum M i).trans (h.sum_row _)⟩
  rintro i (j | ⟨⟩) hij
  · exact add_nonneg (h.nonneg_of_ne (fun e => hij (Sum.inl.inj e)))
      (h.nonneg_of_ne (by simp))
  · exact h.nonneg_of_ne (fun e => hij (Sum.inl.inj e))

private theorem trace_exp_rate_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (card : Fintype.card ι = 2) (Q : Matrix ι ι ℝ) (hQ : IsRateMatrix Q) :
    1 < (NormedSpace.exp Q).trace := by
  let e := Fintype.equivFinOfCardEq card
  let T := NormedSpace.exp Q
  let B := T.reindex e e
  have hs : T ∈ rowStochastic ℝ ι := by
    simpa [T, ctmcTransition] using hQ.ctmcTransition_mem_rowStochastic (by norm_num : 0 ≤ (1 : ℝ))
  have hb : B ∈ rowStochastic ℝ (Fin 2) := reindex_mem_rowStochastic hs
  have hd : 0 < B.det := (det_reindex_self e T).symm ▸ real_det_exp_pos Q
  have h0 := sum_row_of_mem_rowStochastic hb 0
  have h1 := sum_row_of_mem_rowStochastic hb 1
  simp only [Fin.sum_univ_two] at h0 h1
  have htrace : B.trace = T.trace := Equiv.sum_comp e.symm (fun i => T i i)
  change 1 < T.trace
  rw [← htrace, trace_fin_two]
  rw [det_fin_two, show B 0 1 = 1 - B 0 0 by linarith, show B 1 0 = 1 - B 1 1 by linarith] at hd
  linarith

/-- For a centrosymmetric real rate matrix `Q` of order three, its exponential `A` satisfies
`A₁₁ + A₁₃ + A₂₂ > 1` (one-based indices). The positive block is a two-state exponential.
Sources: derived here for order three from Ardiyansyah, Kosta and Roca-Lacostena,
arXiv:2202.05889v2, Lemmas 5.6 and 5.12; the result does not assert a bound in every order. -/
theorem trace_bound_three (Q : Matrix ((Fin 1 ⊕ Unit) ⊕ Fin 1) ((Fin 1 ⊕ Unit) ⊕ Fin 1) ℝ)
    (hQ : IsRateMatrix Q) (hs : ∀ i j, Q (oddReflect i) (oddReflect j) = Q i j) :
    let A := NormedSpace.exp Q
    1 < A (.inl (.inl 0)) (.inl (.inl 0)) + A (.inl (.inl 0)) (.inr 0) +
      A (.inl (.inr ())) (.inl (.inr ())) := by
  have ht := trace_exp_rate_two (by decide) _ (oddPositive_isRateMatrix Q hQ)
  rw [← oddPositive_exp Q hs] at ht
  simpa [trace, diag, Fintype.sum_sum_type, oddPositive, Fin.rev] using ht

/-- For a centrosymmetric real rate matrix `Q` of order four, its exponential `A` satisfies
`A₁₁ + A₁₄ + A₂₂ + A₂₃ > 1` (one-based indices). The positive block is a two-state exponential.
Sources: derived here for order four from Ardiyansyah, Kosta and Roca-Lacostena,
arXiv:2202.05889v2, Lemmas 5.6 and 5.12; the result does not assert a bound in every order. -/
theorem trace_bound_four (Q : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    (hQ : IsRateMatrix Q) (hs : ∀ i j, Q (reflect i) (reflect j) = Q i j) :
    let A := NormedSpace.exp Q
    1 < A (.inl 0) (.inl 0) + A (.inl 0) (.inr 1) +
      A (.inl 1) (.inl 1) + A (.inl 1) (.inr 0) := by
  obtain ⟨X, Y, rfl⟩ := (exists_blocks_iff Q).mpr hs
  have hY : (Y.submatrix Fin.rev Fin.rev).submatrix Fin.rev Fin.rev = Y := by ext; simp
  have hr : IsRateMatrix (substitutionMatrix X (Y.submatrix Fin.rev Fin.rev)) := by
    simpa only [substitutionMatrix, hY] using hQ
  have ht := trace_exp_rate_two (by decide) X ((isRateMatrix_iff _ _).mp hr).1
  rw [trace_fin_two] at ht
  dsimp only
  rw [exp_ofBlocks]
  convert ht using 1 <;> norm_num [ofBlocks, Fin.rev] <;> ring

end Matrix.Centrosymmetric
