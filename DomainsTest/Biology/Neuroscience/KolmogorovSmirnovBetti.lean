/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.KolmogorovSmirnovBetti
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Triangle filtration tests

Two triangles have edge weights `1, 2, 3` and `2, 3, 4`. The examples apply
`WantedExt.Biology.KolmogorovSmirnovBettiWanted.kolmogorov_smirnov_betti_distance` in both
allowed degrees and check adjacency before, at, between, and beyond the edge weights.
-/

namespace DomainsTest.Biology.Neuroscience.KolmogorovSmirnovBetti

open WantedExt.Biology.GraphFiltrationWanted
open WantedExt.Biology.KolmogorovSmirnovBettiWanted

private def firstWeights (e : Sym2 (Fin 3)) : ℝ :=
  if e = s(0, 1) then 1 else if e = s(0, 2) then 2 else 3

private def secondWeights (e : Sym2 (Fin 3)) : ℝ := firstWeights e + 1

private theorem first_positive (e : Sym2 (Fin 3)) : 0 < firstWeights e := by
  unfold firstWeights
  split <;> norm_num
  split <;> norm_num

private theorem second_positive (e : Sym2 (Fin 3)) : 0 < secondWeights e := by
  exact add_pos (first_positive e) (by norm_num)

private theorem first_distinct :
    Set.InjOn firstWeights {e : Sym2 (Fin 3) | ¬e.IsDiag} := by
  intro e he f hf h
  induction e using Sym2.ind with
  | _ a b =>
    induction f using Sym2.ind with
    | _ c d =>
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        norm_num [firstWeights, Sym2.eq_iff, Sym2.mk_isDiag_iff] at *

private theorem second_distinct :
    Set.InjOn secondWeights {e : Sym2 (Fin 3) | ¬e.IsDiag} := by
  intro e he f hf h
  exact first_distinct he hf (add_right_cancel h)

example : ksDistance firstWeights secondWeights 0 =
      (ksValues firstWeights secondWeights 0).max'
        (Finset.image_nonempty.mpr ⟨0, by simp [ksLevels]⟩) ∧
    ∃ t ∈ ksLevels firstWeights secondWeights,
      ksDistance firstWeights secondWeights 0 = ksDiff firstWeights secondWeights 0 t := by
  exact (kolmogorov_smirnov_betti_distance firstWeights secondWeights
    (fun e _ => first_positive e) (fun e _ => second_positive e)
    first_distinct second_distinct 0 (by decide)).2

example : ksDistance firstWeights secondWeights 1 =
      (ksValues firstWeights secondWeights 1).max'
        (Finset.image_nonempty.mpr ⟨0, by simp [ksLevels]⟩) ∧
    ∃ t ∈ ksLevels firstWeights secondWeights,
      ksDistance firstWeights secondWeights 1 = ksDiff firstWeights secondWeights 1 t := by
  exact (kolmogorov_smirnov_betti_distance firstWeights secondWeights
    (fun e _ => first_positive e) (fun e _ => second_positive e)
    first_distinct second_distinct 1 (by decide)).2

example : (binaryNetwork firstWeights 0).Adj 0 1 ∧
    (binaryNetwork secondWeights 0).Adj 0 1 := by
  norm_num [binaryNetwork, SimpleGraph.fromEdgeSet_adj, firstWeights, secondWeights]

example : ¬(binaryNetwork firstWeights 1).Adj 0 1 ∧
    (binaryNetwork secondWeights 1).Adj 0 1 := by
  norm_num [binaryNetwork, SimpleGraph.fromEdgeSet_adj, firstWeights, secondWeights]

example : ¬(binaryNetwork firstWeights (3 / 2)).Adj 0 1 ∧
    (binaryNetwork secondWeights (3 / 2)).Adj 0 1 := by
  norm_num [binaryNetwork, SimpleGraph.fromEdgeSet_adj, firstWeights, secondWeights]

example : binaryNetwork firstWeights 5 = ⊥ ∧ binaryNetwork secondWeights 5 = ⊥ := by
  constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [binaryNetwork, SimpleGraph.fromEdgeSet_adj, firstWeights, secondWeights]

end DomainsTest.Biology.Neuroscience.KolmogorovSmirnovBetti
