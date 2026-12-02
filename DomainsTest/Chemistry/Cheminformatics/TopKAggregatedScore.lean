/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.Cheminformatics.TopKAggregatedScore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum.Inv

/-!
# Tests for the GuacaMol top-1/10/100 score

In the `[0, 1]` benchmark, all ones score one and all zeros score zero. With unit scores in
just the first position or just the first ten positions and zeros elsewhere, the scores are
`37/100` and `7/10`, respectively. Changing the next nine entries from zero to one increases
the vector pointwise, so monotonicity orders their aggregates. The real-valued formula is
not restricted to `[0, 1]`: a constant vector of negative scores retains its negative value.
-/

@[expose] public section

namespace Domains.Chemistry.Cheminformatics.TopKAggregatedScore

private theorem allOnes : guacaMolTopKScore (fun _ => 1) = 1 := guacaMolTopKScore_const 1

private theorem allZeros : guacaMolTopKScore (fun _ => 0) = 0 := guacaMolTopKScore_const 0

private theorem belowBenchmark : guacaMolTopKScore (fun _ => -2) = -2 := guacaMolTopKScore_const _

private def singleHit (i : Fin 100) : ℝ := if i = 0 then 1 else 0

private theorem singleHit_score : guacaMolTopKScore singleHit = 37 / 100 := by
  apply guacaMolTopKScore_single_hit (by simp [singleHit])
  intro i hi
  simp [singleHit, hi]

private def tenHits (i : Fin 100) : ℝ := if i.val < 10 then 1 else 0

private theorem tenHits_score : guacaMolTopKScore tenHits = 7 / 10 := by
  have hsum : (∑ i, tenHits i) = 10 := by
    rw [Fin.sum_univ_add (a := 10) (b := 90)]
    simp [tenHits]
  have hten : (∑ i : Fin 10, tenHits (i.castLE (by decide))) = 10 := by simp [tenHits]
  rw [guacaMolTopKScore, top100Mean, top10Mean, hsum, hten]
  norm_num [tenHits]

private theorem singleHit_le_tenHits : guacaMolTopKScore singleHit ≤ guacaMolTopKScore tenHits := by
  apply guacaMolTopKScore_mono
  intro i
  by_cases hi : i = 0
  · simp [hi, singleHit, tenHits]
  · by_cases hj : i.val < 10 <;> simp [singleHit, hi, tenHits, hj]

end Domains.Chemistry.Cheminformatics.TopKAggregatedScore
