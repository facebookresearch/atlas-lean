/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.ErdosProblem904
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Interval.Set.Defs

/-! # Tests for Erdős Problem 904 -/

namespace MathlibExtTest.Combinatorics.ErdosProblem904

open MathlibExt.Combinatorics.ErdosProblem904Wanted

-- The Turán graph `T(5, 3)` meets the density hypothesis tightly (`m = t_3(5) = 8`),
-- so some triangle has degree sum at least `2 * 3 * 8 / 5`, i.e. at least `10`.
example : ∃ s, (SimpleGraph.turanGraph 5 3).IsNClique 3 s ∧
    10 ≤ ∑ v ∈ s, (SimpleGraph.turanGraph 5 3).degree v := by
  have hcard : n (Fin 5) = 5 := Fintype.card_fin 5
  have hr : 3 ∈ Set.Icc 2 (n (Fin 5)) := by rw [hcard]; decide
  have hm : turanNumber (n (Fin 5)) 3 ≤ (SimpleGraph.turanGraph 5 3).edgeFinset.card := by
    rw [hcard]
  obtain ⟨s, hs, hdeg⟩ := conjecture_holds (Fin 5) (SimpleGraph.turanGraph 5 3) 3 hr hm
  have hm8 : (SimpleGraph.turanGraph 5 3).edgeFinset.card = 8 := by
    show SimpleGraph.turanNumber 5 3 = 8
    rw [SimpleGraph.turanNumber_eq]
    decide
  rw [hcard, hm8] at hdeg
  exact ⟨s, hs, by omega⟩

-- At the endpoint `r = 2`, the Turán graph `T(4, 2)` (`m = t_2(4) = 4`) holds an
-- edge whose endpoints have degree sum at least `2 * 2 * 4 / 4 = 4`.
example : ∃ s, (SimpleGraph.turanGraph 4 2).IsNClique 2 s ∧
    4 ≤ ∑ v ∈ s, (SimpleGraph.turanGraph 4 2).degree v := by
  have hcard : n (Fin 4) = 4 := Fintype.card_fin 4
  have hr : 2 ∈ Set.Icc 2 (n (Fin 4)) := by rw [hcard]; decide
  have hm : turanNumber (n (Fin 4)) 2 ≤ (SimpleGraph.turanGraph 4 2).edgeFinset.card := by
    rw [hcard]
  obtain ⟨s, hs, hdeg⟩ := conjecture_holds (Fin 4) (SimpleGraph.turanGraph 4 2) 2 hr hm
  have hm4 : (SimpleGraph.turanGraph 4 2).edgeFinset.card = 4 := by
    show SimpleGraph.turanNumber 4 2 = 4
    rw [SimpleGraph.turanNumber_eq]
    decide
  rw [hcard, hm4] at hdeg
  exact ⟨s, hs, by omega⟩

-- Above the threshold, the complete graph on four vertices (`m = 6 > t_3(4) = 5`)
-- holds a triangle with degree sum at least `2 * 3 * 6 / 4 = 9`.
example : ∃ s, (⊤ : SimpleGraph (Fin 4)).IsNClique 3 s ∧
    9 ≤ ∑ v ∈ s, (⊤ : SimpleGraph (Fin 4)).degree v := by
  have hcard : n (Fin 4) = 4 := Fintype.card_fin 4
  have hr : 3 ∈ Set.Icc 2 (n (Fin 4)) := by rw [hcard]; decide
  have ht5 : turanNumber 4 3 = 5 := by
    show SimpleGraph.turanNumber 4 3 = 5
    rw [SimpleGraph.turanNumber_eq]
    decide
  have hm6 : (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  have hm : turanNumber (n (Fin 4)) 3 ≤ (⊤ : SimpleGraph (Fin 4)).edgeFinset.card := by
    rw [hcard, ht5, hm6]
    decide
  obtain ⟨s, hs, hdeg⟩ := conjecture_holds (Fin 4) (⊤ : SimpleGraph (Fin 4)) 3 hr hm
  rw [hcard, hm6] at hdeg
  exact ⟨s, hs, by omega⟩

end MathlibExtTest.Combinatorics.ErdosProblem904
