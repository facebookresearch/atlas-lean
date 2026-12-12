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
public import MathlibExt.GameTheory.PebblingCompleteEven
public import MathlibExt.GameTheory.PebblingCompleteThree
public import MathlibExt.GameTheory.PebblingCompleteThreeLargePile
public import MathlibExt.GameTheory.PebblingCompleteThreeEmptyPile
public import MathlibExt.GameTheory.PebblingCompleteTwo
public import MathlibExt.GameTheory.PebblingCompleteThreeOneThreshold
public import MathlibExt.GameTheory.PebblingCompleteFourOneThreshold
public import MathlibExt.GameTheory.PebblingCompleteOddThreshold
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


/-! ### `(k+1:k)`-pebbling on `K_3` -/

end

end MetaMathlibExt
