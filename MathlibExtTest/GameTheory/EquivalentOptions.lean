/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.EquivalentOptions

namespace MathlibExtTest.GameTheory.EquivalentOptions

open MetaMathlibExt.SpragueGrundy

-- Two different legal moves, both to terminal positions.
private def fork : ImpartialGame where
  Pos := Fin 3
  eqDec := inferInstance
  moves p := if p = 2 then {0, 1} else ∅
  rank := Fin.val
  rank_lt := by decide
  start := 2

private lemma terminal_equiv {G H : ImpartialGame} (hg : G.moves G.start = ∅)
    (hh : H.moves H.start = ∅) : MetaMathlibExt.SpragueGrundy.Equiv G H := by
  apply equiv_of_mutual_option_coverage
  · intro p hp; simp [hg] at hp
  · intro q hq; simp [hh] at hq

private lemma matched (p : fork.Pos) (hp : p ∈ fork.moves fork.start) :
    MetaMathlibExt.SpragueGrundy.Equiv {fork with start := p} {nimHeap 1 with start := (0 : Fin 2)} := by
  refine terminal_equiv ?_ ?_
  · exact (show ∀ r : Fin 3, r ∈ fork.moves fork.start → fork.moves r = ∅ by
      unfold fork; decide) p hp
  · change ((Finset.univ : Finset (Fin 2)).filter fun j => j.val < 0) = ∅
    decide

-- A two-option game and a one-option game agree with every context; no bijection is needed.
example (K : ImpartialGame) : IsP (gameSum fork K) (fork.start, K.start) ↔
    IsP (gameSum (nimHeap 1) K) ((nimHeap 1).start, K.start) := by
  apply equiv_of_mutual_option_coverage (G := fork) (H := nimHeap 1) _ _ K
  · exact fun p hp => ⟨(0 : Fin 2), by unfold nimHeap; decide, matched p hp⟩
  · intro q hq
    obtain rfl := (show ∀ r : Fin 2, r ∈ (nimHeap 1).moves (nimHeap 1).start → r = 0 by
      unfold nimHeap; decide) q hq
    have h₀ : (0 : Fin 3) ∈ fork.moves fork.start := by unfold fork; decide
    exact ⟨(0 : Fin 3), h₀, fun X => (matched (0 : Fin 3) h₀ X).symm⟩

-- In contrast, two one-token heaps offer left and right moves but are equivalent to a terminal.
example : let G := nimHeap 1
    MetaMathlibExt.SpragueGrundy.Equiv (gameSum G G) (nimHeap 0) ∧
    ¬ OptionsCoveredBy (gameSum G G) (nimHeap 0) :=
  double_equiv_zero_not_optionsCoveredBy (nimHeap 1) ⟨(0 : Fin 2), by unfold nimHeap; decide⟩

end MathlibExtTest.GameTheory.EquivalentOptions
