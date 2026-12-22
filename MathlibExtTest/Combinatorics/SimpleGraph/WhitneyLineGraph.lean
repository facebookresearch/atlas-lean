/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.WhitneyLineGraph
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

open SimpleGraph SimpleGraph.WhitneyRoot Finset

example : Nonempty ((completeGraph (Fin 3)).lineGraph ≃g (starGraph (0 : Fin 4)).lineGraph) :=
  exceptional_pair.1
example : ¬Nonempty (completeGraph (Fin 3) ≃g starGraph (0 : Fin 4)) := exceptional_pair.2

-- The opposite-edge involution of the tetrahedron sends the three spokes at each
-- vertex to the edges of the opposite triangle. It preserves edge adjacency but is
-- not induced by any permutation of the four vertices.
private abbrev K := completeGraph (Fin 4)
private def edgeMask (e : K.edgeSet) : ℕ := (Finset.univ.filter fun v : Fin 4 => v ∈ e.val).sum
  (fun v => 2 ^ v.val)
private def edge (i j : Fin 4) (h : i ≠ j) : K.edgeSet := ⟨s(i, j), h⟩
private def opp (e : K.edgeSet) : K.edgeSet :=
  match edgeMask e with
  | 3 => edge 2 3 (by decide)
  | 5 => edge 1 3 (by decide)
  | 9 => edge 1 2 (by decide)
  | 6 => edge 0 3 (by decide)
  | 10 => edge 0 2 (by decide)
  | _ => edge 0 1 (by decide)
private def opposite : K.lineGraph ≃g K.lineGraph :=
  { toFun := opp, invFun := opp
    left_inv := by decide +kernel
    right_inv := by decide +kernel
    map_rel_iff' := by
      have all : ∀ e f : K.edgeSet,
          (opp e ≠ opp f ∧ ∃ v : Fin 4, v ∈ (opp e).val ∧ v ∈ (opp f).val) ↔
          (e ≠ f ∧ ∃ v : Fin 4, v ∈ e.val ∧ v ∈ f.val) := by decide +kernel
      exact fun {e f} => all e f }

example : checkStars opposite = false := by decide +kernel
example : ¬∃ i : K ≃g K, i.lineGraph = opposite := by
  rintro ⟨i, eq⟩; have h := (checkStars_spec i.lineGraph).mpr (iso_preserves i)
  rw [eq] at h; exact (by decide +kernel : checkStars opposite ≠ true) h
example : Nonempty (K ≃g K) := ⟨RelIso.refl _⟩
example : checkStars (RelIso.refl K.lineGraph.Adj) = true := by decide +kernel

-- For five vertices the same prescribed-map question has exactly one answer.
example (F : (completeGraph (Fin 5)).lineGraph ≃g (completeGraph (Fin 5)).lineGraph) :
    ∃! i : completeGraph (Fin 5) ≃g completeGraph (Fin 5), i.lineGraph = F :=
  unique_lift_of_large (by decide +kernel) (by decide +kernel) (by decide) F
