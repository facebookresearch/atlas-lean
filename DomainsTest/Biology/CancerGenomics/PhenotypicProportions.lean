/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.CancerGenomics.PhenotypicProportions
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the phenotypic proportions of the linear multitype model

Closed checks on two phenotypes:

- the matrix with rows $(1, 2)$ and $(3, 0)$ has equal net growth rates $3$, so its proportions
  follow $\dot p = pQ$ with $Q = A - 3 I$;
- the diagonal matrix with entries $1$ and $2$ has unequal net growth rates, so no $Q$ makes its
  proportions follow $\dot p = pQ$.
-/

@[expose] public section

namespace DomainsTest.Biology.CancerGenomics.PhenotypicProportions

open Domains.Biology.CancerGenomics.PhenotypicProportions
open Matrix

/-- A matrix with rows $(1, 2)$ and $(3, 0)$, whose row sums are both $3$. -/
def equalRates : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, 0]

example : IsKolmogorov equalRates (equalRates - (3 : ℝ) • 1) := by
  have hk : ∀ i, ∑ j, equalRates i j = 3 := by
    intro i
    fin_cases i <;> norm_num [equalRates, Fin.sum_univ_two]
  obtain ⟨Q, hQ⟩ := (exists_isKolmogorov_iff_and_eq equalRates).1.2 ⟨3, hk⟩
  have h := (exists_isKolmogorov_iff_and_eq equalRates).2 Q 3 hQ hk
  rwa [h] at hQ

/-- The diagonal matrix with entries $1$ and $2$, whose row sums differ. -/
def unequalRates : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 2]

example : ¬ ∃ Q, IsKolmogorov unequalRates Q := by
  rw [(exists_isKolmogorov_iff_and_eq unequalRates).1]
  rintro ⟨k, hk⟩
  have h0 := hk 0
  have h1 := hk 1
  simp [unequalRates, Fin.sum_univ_two] at h0 h1
  linarith

end DomainsTest.Biology.CancerGenomics.PhenotypicProportions
