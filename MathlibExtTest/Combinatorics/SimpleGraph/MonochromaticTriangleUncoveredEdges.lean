/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.MonochromaticTriangleUncoveredEdges

/-! Concrete edge counts and a client of the Erdős 639 bound. -/

namespace MathlibExt.GraphTheory.MonochromaticTriangleUncoveredEdgesTest

open MonochromaticTriangleUncoveredEdgesErdosProblem639Wanted

private def countedPairs {n : ℕ} (c : Sym2 (Fin n) → Fin 2) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ ¬ ∃ z, z ≠ p.1 ∧ z ≠ p.2 ∧
    c s(p.1, z) = c s(p.1, p.2) ∧ c s(p.2, z) = c s(p.1, p.2)

-- Between the parts of sizes 3 and 4 use colour 1; use colour 0 within each part.
private def bipartite : Sym2 (Fin 7) → Fin 2 := Sym2.lift
  ⟨fun x y => if x < 3 ↔ y < 3 then 0 else 1, fun x y => by
    by_cases hx : x < 3 <;> by_cases hy : y < 3 <;> simp [hx, hy]⟩

-- Only crossing edges are uncovered, giving 3 × 4 = 12 at the endpoint n = 7.
example : countedPairs bipartite =
    Finset.univ.filter (fun p : Fin 7 × Fin 7 => p.1 < 3 ∧ 3 ≤ p.2) := by decide +kernel

example :
    {e : Sym2 (Fin 7) | ∃ x y, x ≠ y ∧ e = s(x, y) ∧ ¬ InMonoTriangle bipartite x y}.ncard =
      12 := by
  calc
    _ = (countedPairs bipartite).card := ncard_uncovered_edges_eq_card_ordered_pairs bipartite
    _ = 12 := by decide +kernel

-- On eight vertices colour 12 and the edges 0i (i ≥ 3) blue, and all other edges red.
private def mixed (e : Sym2 (Fin 8)) : Fin 2 :=
  if e = s(1, 2) ∨ ∃ i : Fin 8, 3 ≤ i ∧ e = s(0, i) then 1 else 0

-- All blue edges are uncovered (there is no blue triangle); the only uncovered red edges are
-- 01 and 02. In particular 0, 1, 2 really do form a triangle of uncovered edges.
example : countedPairs mixed =
    {(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7)} := by decide +kernel

example :
    {e : Sym2 (Fin 8) | ∃ x y, x ≠ y ∧ e = s(x, y) ∧ ¬ InMonoTriangle mixed x y}.ncard = 8 := by
  calc
    _ = (countedPairs mixed).card := ncard_uncovered_edges_eq_card_ordered_pairs mixed
    _ = 8 := by decide +kernel

-- The public counting characterization allows this client without unfolding either predicate.
example : (countedPairs bipartite).card ≤ 12 :=
  uncoveredEdgesAtMostQuarter_iff.mp uncoveredEdgesAtMostQuarter_holds 7 (by decide) bipartite

example : (countedPairs mixed).card ≤ 16 :=
  uncoveredEdgesAtMostQuarter_iff.mp uncoveredEdgesAtMostQuarter_holds 8 (by decide) mixed

end MathlibExt.GraphTheory.MonochromaticTriangleUncoveredEdgesTest
