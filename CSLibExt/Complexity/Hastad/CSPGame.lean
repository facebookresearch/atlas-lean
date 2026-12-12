/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Hastad.Pipeline

/-!
# The constraint–variable game and products of projection games

The constraint–variable game of a binary constraint system is satisfiable when the system is, and
has value at most `1 - δ / 2` when every assignment violates a `δ` fraction of the constraints.
Products and powers of games preserve well-formedness and satisfiability, and padding the left
alphabet does not increase the value.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge
University Press 2009, §22.4 (Label Cover from a constraint system); J. Håstad, "Some optimal
inapproximability results", Journal of the ACM 48 (2001), 798-859, §2.4.
-/

@[expose] public section

namespace Cslib.Complexity.Hastad

open Cslib.Complexity.PCPTheorem

/-- **The constraint–variable game is well formed.** -/
theorem cspGame_wellFormed (C : RawCSP16) (hC : C.WellFormed) : (cspGame C).WellFormed := by
  sorry

/-- **Edge count of the constraint–variable game.** It has two edges per constraint. -/
theorem cspGame_edges_length (C : RawCSP16) :
    (cspGame C).edges.length = 2 * C.edges.length := by
  sorry

/-- **Completeness of the constraint–variable game.** A satisfiable system gives a satisfiable
game. -/
theorem cspGame_satisfiable (C : RawCSP16) (hC : C.Satisfiable) : (cspGame C).Satisfiable := by
  sorry

/-- **Soundness of the constraint–variable game.** If every assignment violates at least a `δ`
fraction of the constraints, every labeling makes at most a `1 - δ / 2` fraction of the game's
edges pass. -/
theorem cspGame_valueAtMost (C : RawCSP16) (δ : ℚ) (hC : C.UnsatAtLeast δ) :
    (cspGame C).ValueAtMost (1 - (δ : ℝ) / 2) := by
  sorry

namespace IGame

/-- **Products of well-formed games are well formed.** -/
theorem prod_wellFormed (G H : IGame) (hG : G.WellFormed) (hH : H.WellFormed) :
    (G.prod H).WellFormed := by
  sorry

/-- **Powers of well-formed games are well formed.** -/
theorem pow_wellFormed (G : IGame) (hG : G.WellFormed) (k : ℕ) : (G.pow k).WellFormed := by
  sorry

/-- **Products of satisfiable games are satisfiable.** -/
theorem prod_satisfiable (G H : IGame) (hG : G.Satisfiable) (hH : H.Satisfiable) :
    (G.prod H).Satisfiable := by
  sorry

/-- **Powers of satisfiable games are satisfiable.** -/
theorem pow_satisfiable (G : IGame) (hG : G.Satisfiable) (k : ℕ) : (G.pow k).Satisfiable := by
  sorry

/-- **Padding does not increase the value.** If `G` has value at most `η`, so does its product
with a padding game. -/
theorem prod_padGame_valueAtMost (G : IGame) (M : ℕ) (η : ℝ) (hG : G.ValueAtMost η) :
    (G.prod (padGame M)).ValueAtMost η := by
  sorry

end IGame

end Cslib.Complexity.Hastad
