/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.InformationRetrieval.BinaryIndependence
public import CSLibExt.InformationRetrieval.BM25Properties
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Tests for the binary independence model and BM25 properties
-/

set_option autoImplicit false

open Cslib.InformationRetrieval
open Filter Topology

namespace CSLibExtTest.InformationRetrieval.BinaryIndependence

/-- Two binary documents tied on the query term `0` but differing on the neutral
nonquery term `1` have equal retrieval status values for the query `{0}`. -/
example (M : BinaryIndependenceModel (Fin 2)) :
    M.rsv {0} ![true, true] = M.rsv {0} ![true, false] := by
  have hx : ({0} : Finset (Fin 2)).filter
      (fun t => (![true, true] : Fin 2 → Bool) t = true) = {0} := by
    decide
  have hy : ({0} : Finset (Fin 2)).filter
      (fun t => (![true, false] : Fin 2 → Bool) t = true) = {0} := by
    decide
  unfold BinaryIndependenceModel.rsv
  rw [hx, hy]

/-- At exactly half the corpus the half-smoothed weight is zero. -/
example : rsj 2 1 = 0 :=
  (rsj_eq_zero_iff (N := 2) (n := 1) (by norm_num)).mpr (by norm_num)

/-- Above half the corpus the half-smoothed weight is negative. -/
example : rsj 3 2 < 0 :=
  (rsj_neg_iff (N := 3) (n := 2) (by norm_num)).mpr (by norm_num)

/-- A term more likely under nonrelevance has a negative log-odds coefficient. -/
example : bimWeight (1 / 2) (3 / 4) < 0 := by
  have harg : (1 / 2 : ℝ) * (1 - 3 / 4) / ((3 / 4) * (1 - 1 / 2)) = 1 / 3 := by
    norm_num
  have hpos : (0 : ℝ) < 1 / 3 := by norm_num
  unfold bimWeight
  rw [harg, Real.log_neg_iff hpos]
  norm_num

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

end CSLibExtTest.InformationRetrieval.BinaryIndependence
