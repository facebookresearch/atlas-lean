/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.OverlappingRainbowSampleCount
import Mathlib.Tactic

/-! # Joint rainbow counts for overlapping samples

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.5.5, Definition 3.31 and Proposition 3.33, p. 72; §3.6, Problem 3.2, pp. 73–74. Vadhan defines multiwise uniform hashing and asks about designs with small intersections. The exact joint colorful-event count, rather than just a single sample probability, is derived here. -/

open MathlibExt.Combinatorics.OverlappingRainbowSampleCount
namespace OverlappingRainbowSampleCountTest
-- One common vertex coloured in a palette of three leaves two colours for one private vertex.
example (e : Fin 1 ↪ Fin 3) : Nat.card (Extension e (Fin 1))=2 := by
  classical
  rw [Nat.card_congr (unused e),Nat.card_eq_fintype_card,Fintype.card_embedding_eq,
    Fintype.card_subtype_compl,Fintype.card_range]
  simp

-- Two pairs with one common vertex in a palette of three have twelve joint colorful
-- assignments, not the six assignments that make all three vertices different.
open Classical in
example (A U B : Type*) [Fintype A] [Fintype U] [Fintype B] (hA : Fintype.card A=1)
    (hU : Fintype.card U=0) (hB : Fintype.card B=3) :
    Fintype.card (Σ e : A ↪ B, ((A ↪ {y : B // y ∉ Set.range e}) ×
      (A ↪ {y : B // y ∉ Set.range e})) × (U → B))=12 := by
  rw [joint,hA,hU,hB]; decide +kernel
end OverlappingRainbowSampleCountTest
