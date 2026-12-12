/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.InformationRetrieval.BM25Properties
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-!
# Tests for BM25 properties
-/

set_option autoImplicit false

open Cslib.InformationRetrieval
open Filter Topology

namespace CSLibExtTest.InformationRetrieval.BM25Properties

/-- A one-document corpus over `Fin 2`: the document contains term `0` twice
and term `1` not at all. -/
def corpusRep : Corpus 1 (Fin 2) :=
  ![↑([0, 0] : List (Fin 2))]

/-- Term frequencies in `corpusRep`: the repeated term occurs twice, the absent
term zero times. -/
example : corpusRep.tf 0 0 = 2 ∧ corpusRep.tf 1 0 = 0 := by
  decide

/-- The `k → 0⁺` BM25 query-sum limit counts the repeated term `0` once and the
absent term `1` not at all: the limit is the single coefficient `M.coeff 0`. -/
example (M : BinaryIndependenceModel (Fin 2)) (b docLen avgLen : ℝ) :
    Tendsto (fun k => ∑ t ∈ ({0, 1} : Finset (Fin 2)),
        bm25TermScore (M.coeff t) (corpusRep.tf t 0) k b docLen avgLen)
      (𝓝[>] 0) (𝓝 (M.coeff 0)) := by
  have hlim := tendsto_sum_bm25TermScore_coeff M corpusRep {0, 1} 0 b docLen avgLen
  have hfilter : ({0, 1} : Finset (Fin 2)).filter
      (fun t => decide (t ∈ corpusRep 0) = true) = {0} := by
    decide
  have hrsv : M.rsv {0, 1} (fun t => decide (t ∈ corpusRep 0)) = M.coeff 0 := by
    unfold BinaryIndependenceModel.rsv
    rw [hfilter, Finset.sum_singleton]
  rw [hrsv] at hlim
  exact hlim

/-- The strict saturation theorem applies at common parameter values `k1 = 6/5` and `b = 3/4`,
with document length `10`, average length `20` and weight `2`: the score is nonnegative and
strictly below `(6/5 + 1) * 2` for `tf ≥ 0`, and tends to it as `tf → ∞`. -/
example :
    (∀ tf : ℝ, 0 ≤ tf →
      0 ≤ bm25TermScore 2 tf (6 / 5) (3 / 4) 10 20 ∧
        bm25TermScore 2 tf (6 / 5) (3 / 4) 10 20 < (6 / 5 + 1) * 2) ∧
      Tendsto (fun tf : ℝ => bm25TermScore 2 tf (6 / 5) (3 / 4) 10 20) atTop
        (𝓝 ((6 / 5 + 1) * 2)) :=
  bm25TermScore_strict_saturation_and_tendsto (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [bm25LengthNorm]) (by norm_num)

/-- The positivity hypothesis on the length normalization excludes `b = 1` with document
length `0`, where the factor vanishes and the total formula reaches `(6/5 + 1) * 2` at
`tf = 1`, so the strict bound fails there. -/
example : bm25LengthNorm 1 0 20 = 0 ∧ bm25TermScore 2 1 (6 / 5) 1 0 20 = (6 / 5 + 1) * 2 := by
  norm_num [bm25LengthNorm, bm25TermScore]

end CSLibExtTest.InformationRetrieval.BM25Properties
