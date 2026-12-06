/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GraphTheory.ErdosProblem1080
import Mathlib.Tactic.Linarith

/-!
# Erdős Problem 1080: absence of a uniform linear bound

The disproof implies that no real constant bounds the edge count by the total
vertex count for all finite nonempty six-cycle-free bipartite graphs satisfying
the prescribed first-side cardinality.

Source: Erdos Problems #1080, https://www.erdosproblems.com/1080;
D. de Caen and L. A. Szekely, The maximum size of 4- and 6-cycle free bipartite graphs on m,n
vertices (1992) 135-142, MR1218188, https://www.erdosproblems.com/bibs/DeSz92.
-/

namespace MathlibExtTest.GraphTheory.ErdosProblem1080

open MathlibExt.GraphTheory.ErdosProblem1080Wanted

private theorem no_uniform_linear_bound :
    ¬ ∃ C : ℝ, ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) (X Y : Set V),
      IsBipartition G X Y → X.ncard = ⌊(Fintype.card V : ℝ) ^ (2 / 3 : ℝ)⌋₊ →
      (∀ (v : V) (walk : G.Walk v v), ¬ (walk.IsCycle ∧ walk.length = 6)) →
      (G.edgeSet.ncard : ℝ) ≤ C * Fintype.card V := by
  classical
  rintro ⟨C, hbound⟩
  apply mainPositive_refuted
  refine ⟨max C 0 + 1, by linarith only [le_max_right C 0], ?_⟩
  intro V _ _ G X Y hb hx he
  by_contra hcycle
  have hn : ∀ (v : V) (walk : G.Walk v v), ¬ (walk.IsCycle ∧ walk.length = 6) :=
    fun v walk hw => hcycle ⟨v, walk, hw⟩
  have hu := hbound V G X Y hb hx hn
  have hcard : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hC : C < max C 0 + 1 := by linarith only [le_max_left C 0]
  exact (not_lt_of_ge hu) (lt_of_lt_of_le (mul_lt_mul_of_pos_right hC hcard) he)

end MathlibExtTest.GraphTheory.ErdosProblem1080
