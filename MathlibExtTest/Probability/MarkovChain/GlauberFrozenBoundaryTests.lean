/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.Probability.MarkovChain.GlauberFrozenBoundary

/-! # Tests for heat-bath coloring updates with a frozen boundary -/

open SimpleGraph

private theorem neighbors_two (w : Fin 2) [Fintype ((⊤ : SimpleGraph (Fin 2)).neighborSet w)] :
    (⊤ : SimpleGraph (Fin 2)).neighborFinset w = if w = 0 then {1} else {0} := by
  ext v
  rw [mem_neighborFinset]
  fin_cases w <;> fin_cases v <;> decide

private theorem neighbors_three (w : Fin 3) [Fintype ((⊤ : SimpleGraph (Fin 3)).neighborSet w)] :
    (⊤ : SimpleGraph (Fin 3)).neighborFinset w = Finset.univ.erase w := by
  ext v
  rw [mem_neighborFinset]
  simp [ne_comm]

private def edgeStart : Fin 2 → Fin 3 := ![1, 0]

private def baseline : (⊤ : SimpleGraph (Fin 2)).Coloring (Fin 3) :=
  Coloring.mk edgeStart (by decide)

-- At site 0 the neighbor uses 0, so the two available colors are 1 and 2.
-- In particular the diagonal entry is 1/2, not the 2/3 of proposal and rejection.
private theorem frozen_edge_row (e : (Fin 2 → Fin 3) ≃ Fin 9) (y : Fin 2 → Fin 3) :
    ((⊤ : SimpleGraph (Fin 2)).glauberFrozenBoundary {0} (by simp) e).1.prob
        (e edgeStart) (e y) = if y 1 = 0 ∧ y 0 ≠ 0 then 1 / 2 else 0 := by
  classical
  have hA : (Finset.univ : Finset (Fin 3)) \ {0} = {1, 2} := by decide
  have hy : y 0 ∈ ({1, 2} : Finset (Fin 3)) ↔ y 0 ≠ 0 := by
    generalize y 0 = c
    fin_cases c <;> decide
  rw [glauberFrozenBoundary_prob]
  norm_num [neighbors_two, hA, hy, Fin.forall_fin_two, edgeStart, ne_comm]

-- Properness alone is not enough: the color at site 1 must also still be 0.
-- These conditions pick out exactly the two hand-enumerated proper maps (1,0) and (2,0).
private theorem frozen_edge_states (e : (Fin 2 → Fin 3) ≃ Fin 9) (y : Fin 2 → Fin 3) :
    y ∈ ((⊤ : SimpleGraph (Fin 2)).glauberFrozenBoundary {0} (by simp) e).2 baseline ↔
      y 1 = 0 ∧ y 0 ≠ 0 := by
  rw [mem_glauberFrozenBoundary_iff]
  have hb : baseline 1 = 0 := by decide
  by_cases h : y 1 = 0 <;> simp [Fin.forall_fin_two, hb, h, ne_comm]

-- As a client, enumerate the whole reachable frozen-boundary state space in one step.
example (e : (Fin 2 → Fin 3) ≃ Fin 9) (y : Fin 2 → Fin 3) :
    0 < ((⊤ : SimpleGraph (Fin 2)).glauberFrozenBoundary {0} (by simp) e).1.prob
        (e edgeStart) (e y) ↔
      y ∈ ((⊤ : SimpleGraph (Fin 2)).glauberFrozenBoundary {0} (by simp) e).2 baseline := by
  rw [frozen_edge_row, frozen_edge_states]
  split_ifs <;> norm_num [*]

-- With both sites eligible, each has probability 1/2. Only choosing site 1
-- can yield (1,2), and its two available colors are 0 and 2. Either site can hold.
example (e : (Fin 2 → Fin 3) ≃ Fin 9) :
    let P := ((⊤ : SimpleGraph (Fin 2)).glauberFrozenBoundary Finset.univ (by simp) e).1
    P.prob (e edgeStart) (e ![1, 2]) = 1 / 4 ∧ P.prob (e edgeStart) (e edgeStart) = 1 / 2 := by
  classical
  have hA₀ : (Finset.univ : Finset (Fin 3)) \ {0} = {1, 2} := by decide
  have hA₁ : (Finset.univ : Finset (Fin 3)) \ {1} = {0, 2} := by decide
  dsimp only
  simp_rw [glauberFrozenBoundary_prob, Fin.sum_univ_two]
  norm_num [neighbors_two, hA₀, hA₁, Fin.forall_fin_two, edgeStart]

-- The two frozen neighbors exhaust the palette at site 0. The improper input holds.
example (e : (Fin 3 → Fin 2) ≃ Fin 8) :
    let x : Fin 3 → Fin 2 := ![0, 0, 1]
    let P := ((⊤ : SimpleGraph (Fin 3)).glauberFrozenBoundary {0} (by simp) e).1
    P.prob (e x) (e x) = 1 ∧ P.prob (e x) (e ![1, 0, 1]) = 0 := by
  classical
  have hN : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have hA : (Finset.univ : Finset (Fin 2)) \ {0, 1} = ∅ := by decide
  have hne : (![1, 0, 1] : Fin 3 → Fin 2) ≠ ![0, 0, 1] := by decide
  dsimp only
  simp_rw [glauberFrozenBoundary_prob]
  norm_num [neighbors_three, hN, hA, hne]

-- Both frozen neighbors now use 0. Updating site 0 to 1 is certain even though
-- the edge between the neighbors remains improper.
example (e : (Fin 3 → Fin 2) ≃ Fin 8) :
    ((⊤ : SimpleGraph (Fin 3)).glauberFrozenBoundary {0} (by simp) e).1.prob
        (e ![0, 0, 0]) (e ![1, 0, 0]) = 1 := by
  classical
  have hN : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have hA : (Finset.univ : Finset (Fin 2)) \ {0} = {1} := by decide
  rw [glauberFrozenBoundary_prob]
  norm_num [neighbors_three, hN, hA, Fin.forall_fin_succ]

-- An isolated update site can use a color that occurs on a frozen nonneighbor.
example (e : (Fin 2 → Fin 2) ≃ Fin 4) :
    ((⊥ : SimpleGraph (Fin 2)).glauberFrozenBoundary {0} (by simp) e).1.prob
        (e ![1, 0]) (e ![0, 0]) = 1 / 2 := by
  classical
  rw [glauberFrozenBoundary_prob]
  norm_num [neighborFinset_bot, Fin.forall_fin_two]
