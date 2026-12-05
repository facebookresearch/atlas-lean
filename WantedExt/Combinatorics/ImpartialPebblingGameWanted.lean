/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Order.Bounds.Defs
public import MathlibExt.GameTheory.ImpartialPebblingGame
public import MathlibExt.GameTheory.PebblingCompleteThree
public import MathlibExt.GameTheory.PebblingCompleteThreeLargePile
public import MathlibExt.GameTheory.PebblingCompleteThreeEmptyPile
public import MathlibExt.GameTheory.PebblingCompleteTwo
public import MathlibExt.GameTheory.PebblingCompleteThreeOneThreshold
public import MathlibExt.GameTheory.PebblingCompleteFourOneThreshold
public import MathlibExt.GameTheory.PebblingCycleFourParity

/-!
# Impartial two-player `(k+1:k)`-pebbling games on `K_3` and `C_4`

Statements from Kayla Barker, Mia DeStefano, Eugene Fiorini, Michael Gohn, Joe Miller,
Jacob Roeder, and Tony W. H. Wong, *Generalized Impartial Two-player Pebbling Games on `K_3`
and `C_4`*, Journal of Integer Sequences 27 (2024), Article 24.5.8.

A position on a simple graph `G` on `Fin n` is a pebble count `a : Fin n → ℕ`. A
`(k+1:k)`-pebbling move removes `k+1` pebbles from a vertex and adds `k` pebbles to an
adjacent vertex; the last player to move wins (normal play). P-games are the existing
`MetaMathlibExt.SpragueGrundy.IsP` of `pebblingGame G k`. The complete graph `K_n` is
`(⊤ : SimpleGraph (Fin n))`; the cycle `C_4` is Mathlib's `SimpleGraph.cycleGraph 4`, whose
vertex `v_i` is adjacent to `v_{i ± 1}` with indices in `Fin 4` (addition mod `4`, as in the
paper). The paper's equivalence class `Γ{a₁,a₂,a₃}` of `K_3` games is written as the
positions `![a₁, a₂, a₃] ∘ σ` for permutations `σ` of `Fin 3`.
-/

namespace MetaMathlibExt

@[expose] public section

open SpragueGrundy

/-! ### Theorem 1 (Fiorini, Lind, Woldar, and Wong), quoted -/


/-- **All-N threshold of $(2:1)$-pebbling on $K_n$ for odd $n$.** For every odd $n \ge 5$, the
least number $m$ such that every $(2:1)$-pebbling game on the complete graph $K_n$ with $m$
pebbles in total is an N-game, written $m^{(2:1)}(K_n)$, exists and equals $n + 2$.

Source: Barker, DeStefano, Fiorini, Gohn, Miller, Roeder, and Wong, *Generalized Impartial
Two-player Pebbling Games on `K_3` and `C_4`*, Journal of Integer Sequences 27 (2024),
Article 24.5.8, Theorem 1(d), quoting Fiorini, Lind, Woldar, and Wong (2021). -/
public theorem_wanted isLeast_pebblingAllNTotals_complete_odd (n : ℕ) (hn : 5 ≤ n)
    (hodd : Odd n) : IsLeast (pebblingAllNTotals (⊤ : SimpleGraph (Fin n)) 1) (n + 2)

/-- **All-N threshold of $(2:1)$-pebbling on $K_n$ for even $n$.** For every even $n \ge 6$, the
least number $m$ such that every $(2:1)$-pebbling game on the complete graph $K_n$ with $m$
pebbles in total is an N-game, written $m^{(2:1)}(K_n)$, exists and equals $n + 7$.

Source: Barker, DeStefano, Fiorini, Gohn, Miller, Roeder, and Wong, *Generalized Impartial
Two-player Pebbling Games on `K_3` and `C_4`*, Journal of Integer Sequences 27 (2024),
Article 24.5.8, Theorem 1(e), quoting Fiorini, Lind, Woldar, and Wong (2021). -/
public theorem_wanted isLeast_pebblingAllNTotals_complete_even (n : ℕ) (hn : 6 ≤ n)
    (heven : Even n) : IsLeast (pebblingAllNTotals (⊤ : SimpleGraph (Fin n)) 1) (n + 7)

/-! ### `(k+1:k)`-pebbling on `K_3` -/

end

end MetaMathlibExt
