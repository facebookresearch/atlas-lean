/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Algebra.BigOperators.Field

/-!
# Kinase motif specificity matrices

A positional scanning peptide array measures, for a kinase, a densitometry matrix `P` whose rows
are candidate residues `a` and whose columns are positions `j` relative to the phospho-acceptor.
Normalizing each column by the total signal of the randomized residues `R` gives the specificity
matrix `M a j = P a j / ∑ b ∈ R, P b j`, whose randomized entries sum to one in each column. A
substrate peptide `s` is scored by the product of its entries `M (s j) j`, divided by the
probability `∏ j, q (s j)` of the peptide under a random background `q`. The score is `1` for a
peptide whose residues are exactly as frequent as background at every position, and its logarithm
is the sum of the per-position log-odds `log (M (s j) j / q (s j))`.

## Main definitions and results

* `substrateScore`: the multiplicative substrate score `(∏ j, M (s j) j) / ∏ j, q (s j)` under the
  column-normalized specificity matrix `M`.
* `substrateScore_spec`: the columns of `M` sum to one over the randomized residues, the score of
  a peptide whose residues are as frequent as background is `1`, and the logarithm of the score is
  the sum of the per-position log-odds.

## References

* J. L. Johnson, T. M. Yaron, E. M. Huntsman et al., "An atlas of substrate specificities for the
  human serine/threonine kinome", *Nature* 613 (2023), 759–766, Methods, "Matrix processing" and
  "Substrate scoring". https://doi.org/10.1038/s41586-022-05575-3
-/

namespace Domains.Biology.ComputationalBiology.KinaseSpecificityMatrix

variable {A J : Type*} [Fintype J]

/-- **Normalized specificity matrix and multiplicative substrate score** (Johnson et al. 2023,
Methods, "Matrix processing" and "Substrate scoring"). Let `P` be a peptide-array densitometry
matrix whose rows are indexed by candidate residues `a : A` and whose columns are indexed by the
finitely many positions `j : J` relative to the phospho-acceptor, and let `R : Finset A` be the
randomized residues. Column-normalizing by the total signal of the randomized residues gives the
specificity matrix

`M a j = P a j / ∑ b ∈ R, P b j`, with `∑ b ∈ R, M b j = 1`.

For a substrate peptide `s : J → A` and a random background `q : A → ℝ`, the score of `s` under `M`
is the product of the corresponding entries, rescaled by the probability of the peptide under the
background:

`S(s) = (∏ j, M (s j) j) / ∏ j, q (s j)`.

So `S(s) = 1` for a peptide whose residues are exactly as frequent as background at every
position, and `log S(s) = ∑ j, log (M (s j) j / q (s j))` is additive across positions;
`substrateScore_spec` proves these three relations, for nonzero column totals and background
frequencies and, for the logarithm, nonzero entries `M (s j) j`. Lean's convention `x / 0 = 0`
makes a column of zero total signal zero and the score zero when some `q (s j) = 0`. -/
@[expose] public noncomputable def substrateScore (P : Matrix A J ℝ) (R : Finset A) (q : A → ℝ)
    (s : J → A) : ℝ :=
  (∏ j, P (s j) j / ∑ b ∈ R, P b j) / ∏ j, q (s j)

/-- **Column sums, background peptides and log-additivity of the substrate score** (Johnson et al.
2023, Methods, "Matrix processing" and "Substrate scoring"). Let `P` be a densitometry matrix with
rows indexed by residues `a : A` and columns by the finitely many positions `j : J`, let
`R : Finset A` be the randomized residues, let `M a j = P a j / ∑ b ∈ R, P b j` be the specificity
matrix, and let `q : A → ℝ` be a background. Then:

1. in every column `j` whose total randomized signal `∑ b ∈ R, P b j` is nonzero, the randomized
   entries of `M` sum to one, `∑ b ∈ R, M b j = 1`;
2. for a substrate peptide `s : J → A` with `q (s j) ≠ 0` at every position, if the residues of
   `s` are exactly as frequent as background at every position, `M (s j) j = q (s j)`, then its
   score `substrateScore P R q s` is `1`;
3. for such a peptide with `M (s j) j ≠ 0` at every position, the natural logarithm of its score
   is the sum of the per-position log-odds:
   `Real.log (substrateScore P R q s) = ∑ j, Real.log (M (s j) j / q (s j))`. -/
public theorem substrateScore_spec (P : Matrix A J ℝ) (R : Finset A) (q : A → ℝ)
    (M : Matrix A J ℝ) (hM : ∀ a j, M a j = P a j / ∑ b ∈ R, P b j) :
    (∀ j, ∑ b ∈ R, P b j ≠ 0 → ∑ b ∈ R, M b j = 1) ∧
      ∀ s : J → A, (∀ j, q (s j) ≠ 0) →
        ((∀ j, M (s j) j = q (s j)) → substrateScore P R q s = 1) ∧
        ((∀ j, M (s j) j ≠ 0) →
          Real.log (substrateScore P R q s) = ∑ j, Real.log (M (s j) j / q (s j))) := by
  refine ⟨fun j hj ↦ ?_, fun s hq ↦ ?_⟩
  · simp_rw [hM]
    rw [← Finset.sum_div, div_self hj]
  -- The score is the product of the entries of `M` over the product of the background.
  have hS : substrateScore P R q s = (∏ j, M (s j) j) / ∏ j, q (s j) := by
    simp only [substrateScore, hM]
  have hq' : ∏ j, q (s j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ ↦ hq j
  refine ⟨fun hMq ↦ ?_, fun hM0 ↦ ?_⟩
  · rw [hS, Finset.prod_congr rfl fun j _ ↦ hMq j, div_self hq']
  · rw [hS, Real.log_div (Finset.prod_ne_zero_iff.2 fun j _ ↦ hM0 j) hq',
      Real.log_prod fun j _ ↦ hM0 j, Real.log_prod fun j _ ↦ hq j, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (Real.log_div (hM0 j) (hq j)).symm

end Domains.Biology.ComputationalBiology.KinaseSpecificityMatrix
