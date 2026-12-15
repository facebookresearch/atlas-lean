/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import MathlibExt.Combinatorics.SimpleGraph.AlonComplementaryListColoring

open SimpleGraph MathlibExt.GraphTheory.ErdosProblem753Wanted

private def part : Fin 3 → Fin 2 := ![0, 0, 1]

private def graph : SimpleGraph (Fin 3) := (⊤ : SimpleGraph (Fin 2)).comap part

private def lists : Fin 3 → Finset (Fin 3) := ![{0, 1}, {0, 2}, {1, 2}]

-- The last part has one vertex. Only the two distinct vertices of the first part
-- are adjacent in the complement.
example : ∀ u v : Fin 3, graphᶜ.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
  simp only [graph, compl_adj, comap_adj, top_adj, not_ne_iff]
  decide

-- Of the eight splits of the palette, only 001, 010, and 011 meet all three lists.
example : ((Finset.univ : Finset (Fin 3 → Fin 2)).filter
    (fun f => ∀ v : Fin 3, ∃ c ∈ lists v, f c = part v)).card = 3 := by
  decide

-- The split 001 allows reuse of color 0 in the first part.
example : ∃ c : graph.Coloring (Fin 3), ∀ v, c v ∈ lists v := by
  let c : Fin 3 → Fin 3 := ![0, 0, 2]
  have hvalid : ∀ u v : Fin 3, part u ≠ part v → c u ≠ c v := by decide
  have hlist : ∀ v : Fin 3, c v ∈ lists v := by decide
  exact ⟨Coloring.mk c (fun {u v} h => hvalid u v h), hlist⟩

-- In the complement the first part must instead receive distinct representatives.
-- Its color 1 can be reused in the second part.
example : ∃ c : graphᶜ.Coloring (Fin 3), ∀ v, c v ∈ lists v := by
  let c : Fin 3 → Fin 3 := ![1, 0, 1]
  have hvalid : ∀ u v : Fin 3, u ≠ v ∧ part u = part v → c u ≠ c v := by decide
  have hlist : ∀ v : Fin 3, c v ∈ lists v := by decide
  exact ⟨Coloring.mk c (fun {u v} h => hvalid u v ⟨h.1, not_ne_iff.mp h.2⟩), hlist⟩

-- A graph with one vertex can use any color from a nonempty list but cannot use zero colors.
example : listChromaticNumber (⊥ : SimpleGraph (Fin 1)) = 1 := by
  apply listChromaticNumber_eq_of_isListColorable SimpleGraph.isListColorable_bot_one
  intro j hj h
  have hj0 : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)
  subst j
  obtain ⟨c⟩ := h.colorable
  exact Fin.elim0 (c 0)

-- On the countably infinite complete graph, every proper coloring is injective.
-- Finite palettes are therefore impossible, so the set of feasible bounds is empty.
example : listChromaticNumber (⊤ : SimpleGraph ℕ) = 0 := by
  apply listChromaticNumber_eq_zero_of_not_isListColorable
  intro k h
  obtain ⟨c⟩ := h.colorable
  exact not_injective_infinite_finite c (SimpleGraph.Hom.injective_of_top_hom c)

example : alonUpperBound := alonUpperBound_holds
