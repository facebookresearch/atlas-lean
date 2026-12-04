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

end CSLibExtTest.InformationRetrieval.BM25Properties
