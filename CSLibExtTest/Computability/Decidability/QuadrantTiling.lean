/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.QuadrantTiling
public import Mathlib.Algebra.Group.Nat.Even
public import Mathlib.Data.Fintype.Basic

/-!
# Tests for the quadrant tiling problem

With one tile and every pair allowed, the instance is solvable; with no allowed horizontal pair,
or with no tiles at all, it is not. With two tiles and only unequal neighbours allowed, the
checkerboard colouring by the parity of $i + j$ is a solution. The general solvability takes an
infinite type of tiles too: on the natural numbers with strictly increasing neighbours, the tiling
$(i, j) \mapsto i + j$ is a solution.
-/

@[expose] public section

open Cslib.QuadrantTilingWanted

namespace CSLibExtTest.Computability.Decidability.QuadrantTiling

-- One tile with every pair allowed: the constant tiling is a solution.
example : (quadrant_tiling_problem_wanted Unit Set.univ Set.univ).1 :=
  (quadrant_tiling_problem_wanted Unit Set.univ Set.univ).2.mpr
    ⟨fun _ => (), fun _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩⟩

-- No allowed horizontal pair: no tiling exists.
example : ¬ (quadrant_tiling_problem_wanted Unit ∅ Set.univ).1 := fun h => by
  obtain ⟨τ, hτ⟩ := (quadrant_tiling_problem_wanted Unit ∅ Set.univ).2.mp h
  exact (hτ 0 0).1

-- No tiles at all: no map from the quadrant exists.
example : ¬ (quadrant_tiling_problem_wanted Empty Set.univ Set.univ).1 := fun h => by
  obtain ⟨τ, -⟩ := (quadrant_tiling_problem_wanted Empty Set.univ Set.univ).2.mp h
  exact (τ (0, 0)).elim

-- Two tiles with only unequal neighbours allowed: the checkerboard is a solution.
example : (quadrant_tiling_problem_wanted Bool {p | p.1 ≠ p.2} {p | p.1 ≠ p.2}).1 := by
  refine (quadrant_tiling_problem_wanted Bool {p | p.1 ≠ p.2} {p | p.1 ≠ p.2}).2.mpr
    ⟨fun p => decide (Even (p.1 + p.2)), fun i j => ⟨?_, ?_⟩⟩
  · simp [Nat.add_right_comm i 1 j, Nat.even_add_one]
  · simp [← Nat.add_assoc, Nat.even_add_one]

-- Infinitely many tiles, outside the hypotheses of `quadrant_tiling_problem_wanted`: the natural
-- numbers with strictly increasing neighbours are tiled by `(i, j) ↦ i + j`.
example : HasQuadrantTiling ℕ {p | p.1 < p.2} {p | p.1 < p.2} :=
  ⟨fun p => p.1 + p.2, fun i j =>
    ⟨show i + j < i + 1 + j by omega, show i + j < i + (j + 1) by omega⟩⟩

end CSLibExtTest.Computability.Decidability.QuadrantTiling
