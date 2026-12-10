/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.IdenticalConditionBatch

/-!
# Tests for identical condition and batch columns

On the two-sample design `X = !![1, 0, 0; 1, 1, 1]`, with intercept column `1` and
identical condition and batch columns `![0, 1]`, and concrete coefficients
`β = ![1, 2, 3]`, these tests exercise the rank bound `X.rank < 3`, the predictor values
`X *ᵥ β = ![1, 6]`, a nonzero transfer (`t = 5`) preserving the predictor while moving
both separate coefficients, the transferred predictor values, and a non-identifiability
corollary: a coefficient vector distinct from `β` with the same linear predictor. A final
check shows the nonzero hypothesis is sharp: at `t = 0` the transfer changes nothing.

Sources: Love, Anders and Huber, DESeq2 1.46.0, "Model matrix not full rank", subsection
"Linear combinations"
(https://bioconductor.org/packages/3.20/bioc/vignettes/DESeq2/inst/doc/DESeq2.html);
Holmes and Huber, §8.7.1, equation 8.1, with the interaction omitted
(https://web.stanford.edu/class/bios221/book/08-chap.html#sec-countdata-lm);
Axler, *Linear Algebra Done Right*, 4th ed., §3B, Definition 3.11 and Theorem 3.21
(https://linear.axler.net/LADR4e.pdf). The finite sample index supplies the finite-dimensional
setting for rank–nullity; no independence of the remaining columns is assumed.
-/

@[expose] public section

namespace DomainsTest.Biology.IdenticalConditionBatch

open Matrix
open Domains.Biology.IdenticalConditionBatch

/-- Two-sample design with intercept `1` and identical condition/batch columns `![0, 1]`. -/
private def X : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 0; 1, 1, 1]

/-- The intercept column of `X` is `1`. -/
private theorem hintercept : ∀ i, X i 0 = 1 := by
  intro i
  fin_cases i <;> rfl

/-- The condition and batch columns of `X` agree. -/
private theorem hidentical : ∀ i, X i 1 = X i 2 := by
  intro i
  fin_cases i <;> rfl

/-- The rank bound on the two-sample design. -/
private theorem rank_lt_three : X.rank < 3 :=
  (rank_lt_three_and_nonidentifiable 2 X hintercept hidentical).1

/-- Concrete coefficients with distinct entries. -/
private def β : Fin 3 → ℝ := ![1, 2, 3]

/-- The linear predictor on the two-sample design at `β`. -/
private theorem predictor_values : X *ᵥ β = ![1, 6] := by
  funext i
  fin_cases i <;> simp [X, β, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_three]; ring

/-- A nonzero transfer on the concrete instance: predictor preserved, both separate
coefficients moved. -/
private theorem transfer_concrete :
    X *ᵥ ![β 0, β 1 + 5, β 2 - 5] = X *ᵥ β ∧
      β 1 + 5 ≠ β 1 ∧ β 2 - 5 ≠ β 2 :=
  (rank_lt_three_and_nonidentifiable 2 X hintercept hidentical).2 β 5 (by simp)

/-- The transferred predictor takes the same values. -/
private theorem transfer_preserves_values : X *ᵥ ![1, 2 + 5, 3 - 5] = ![1, 6] := by
  simpa [β] using transfer_concrete.1.trans predictor_values

/-- Non-identifiability: a coefficient vector distinct from `β` gives the same predictor. -/
private theorem exists_distinct_same_predictor (β : Fin 3 → ℝ) :
    ∃ β' : Fin 3 → ℝ, β' ≠ β ∧ X *ᵥ β' = X *ᵥ β := by
  have h := (rank_lt_three_and_nonidentifiable 2 X hintercept hidentical).2 β 1 one_ne_zero
  refine ⟨![β 0, β 1 + 1, β 2 - 1], ?_, h.1⟩
  intro hcon
  simpa using congrFun hcon 1

/-- The nonzero hypothesis is sharp: at `t = 0` the transfer changes nothing. -/
private theorem zero_transfer_changes_nothing (β : Fin 3 → ℝ) : ¬ β 1 + 0 ≠ β 1 := by
  simp

end DomainsTest.Biology.IdenticalConditionBatch
