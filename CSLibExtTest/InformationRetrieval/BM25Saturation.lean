/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.InformationRetrieval.BM25Saturation
import Mathlib.Tactic.NormNum

/-! Tests for the BM25 saturation limit and the finite-selection equality criterion. -/

namespace Cslib.InformationRetrieval

open Filter Topology

-- Half saturation occurs at tf = kB, not at tf = k unless B happens to be one.
-- Here b = 1/2, dl/avg = 3, B = 2 and k = 3; dividing tf = 6 by B gives 3.
example : bm25TermScore 5 6 3 (1 / 2) 3 1 = 10 ∧
    (3 + 1) * 5 - bm25TermScore 5 6 3 (1 / 2) 3 1 = 10 := by
  norm_num [bm25TermScore, bm25LengthNorm]

example : Tendsto (fun tf => bm25TermScore 5 tf 3 (1 / 2) 3 1) atTop (𝓝 20) := by
  convert (bm25TermScore_strict_saturation_and_tendsto (w := 5) (k1 := 3) (b := 1 / 2)
    (docLen := 3) (avgLen := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num [bm25LengthNorm]) (by norm_num)).2 using 1
  norm_num

-- A negative term coefficient approaches its asymptote from above; a zero normalization
-- can attain the asymptote already at positive finite frequency. Neither gives the strict bound.
example : -2 < bm25TermScore (-1) 1 1 0 1 1 ∧ bm25TermScore 1 1 1 1 0 1 = 2 := by
  norm_num [bm25TermScore, bm25LengthNorm]

private def items (i : Fin 3) : ℝ := if i = 2 then 0 else 1

private noncomputable def score (s : Finset (Fin 3)) : ℝ := bm25TermScore 1 (∑ i ∈ s, items i) 1 0 1 1

-- Two independent positive contributions give strict diminishing returns: 4/3 versus 2.
example : score {0, 1} + score ∅ = 4 / 3 ∧ score {0} + score {1} = 2 := by
  norm_num [score, bm25TermScore, bm25LengthNorm, items, Finset.sum_insert]

-- These selections are incomparable, but one exclusive part contributes zero frequency;
-- the equality condition cares about mass, not just about set inclusion.
example : score ({0, 2} ∪ {0, 1}) + score ({0, 2} ∩ {0, 1}) = score {0, 2} + score {0, 1} := by
  apply (bm25TermScore_submodular (w := 1) (k := 1) (b := 0) (dl := 1) (avg := 1)
    (by norm_num) (by norm_num) (by norm_num [bm25LengthNorm]) items
    (fun i => by unfold items; split <;> norm_num) {0, 2} {0, 1}).2.mpr
  right; left
  have hs : ({0, 2} : Finset (Fin 3)) \ {0, 1} = {2} := by decide
  rw [hs, Finset.sum_singleton]; rfl

end Cslib.InformationRetrieval
