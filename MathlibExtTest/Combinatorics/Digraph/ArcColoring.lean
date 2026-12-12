/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Digraph.ArcColoring

open Digraph.ArcColoring Finset

-- Both tournaments have underlying K₃. The cyclic tournament's arc graph needs three colors;
-- the transitive tournament's needs only two. The symmetric criterion does not apply to them.
private abbrev cyclic : Digraph (Fin 3) := Digraph.mk' fun x y => decide (y = x + 1)
private abbrev ordered : Digraph (Fin 3) := Digraph.mk' fun x y => decide (x < y)

example : search cyclic 2 = false ∧ search cyclic 3 = true ∧ search ordered 2 = true ∧
    search ordered 1 = false := by decide +kernel

example : ¬Colorable (delta cyclic) 2 := fun h => by
  have bad := (search_spec cyclic 2).mpr h
  exact (show search cyclic 2 ≠ true by decide +kernel) bad

-- At the binomial boundary six ordinary colors fit in the two-element layer of four bits;
-- seven no longer do. Check the actual chromatic number, not just the arithmetic.
example : (onDarts (⊤ : SimpleGraph (Fin 6))).chromaticNumber = 4 := by
  rw [symmetric_number _ (show (⊤ : SimpleGraph (Fin 6)).chromaticNumber = (6 : ℕ) by simp)]
  exact_mod_cast (show inverseCapacity 6 = 4 by decide +kernel)

example : (onDarts (⊤ : SimpleGraph (Fin 7))).chromaticNumber = 5 := by
  rw [symmetric_number _ (show (⊤ : SimpleGraph (Fin 7)).chromaticNumber = (7 : ℕ) by simp)]
  exact_mod_cast (show inverseCapacity 7 = 5 by decide +kernel)

example {V : Type*} (G : SimpleGraph V) (d : G.Dart) : (onDarts G).Adj d d.symm :=
  ⟨d.symm_ne.symm, Or.inl rfl⟩

-- The binary palettes realize an optimal shift coloring: 0→1 takes bit 0, then 1→2 takes
-- bit 1. Both a genuine boundary shift and its triangle-free condition are checked below.
private abbrev bitSep {x y : Fin 3} (h : ordered.Adj x y) :
    ¬binaryPalette 2 y.val ⊆ binaryPalette 2 x.val :=
  binary_gain (show x.val < y.val from of_decide_eq_true h) (by omega)

example : pickColor ordered (fun v => binaryPalette 2 v.val) (@bitSep)
      ⟨(0, 1), by decide⟩ = 0 ∧
    pickColor ordered (fun v => binaryPalette 2 v.val) (@bitSep)
      ⟨(1, 2), by decide⟩ = 1 := by decide +kernel

example : (shiftGraph 33).chromaticNumber = 6 ∧ (shiftGraph 33).CliqueFree 3 := by
  exact ⟨(shift_number 33).trans (by decide +kernel), shift_triangle_free _⟩

-- The zero palette colors an empty arc set but cannot color even one loop. A single-loop
-- digraph has a loop in its arc graph too; a direction-forgetting test must not erase it.
example : search (⊥ : Digraph (Fin 1)) 0 = true ∧ search (⊤ : Digraph (Fin 1)) 3 = false ∧
    inverseCapacity 0 = 0 ∧ inverseCapacity 1 = 0 := by decide +kernel

-- There is no finite binomial threshold for the infinite clique.
example : (onDarts (⊤ : SimpleGraph ℕ)).chromaticNumber = ⊤ :=
  (symmetric_infinite _).mpr (SimpleGraph.chromaticNumber_top_eq_top_of_infinite ℕ)

-- Arc labels 0 and 1 both go from 0 to 1; label 2 returns from 1 to 0. The two parallel
-- labels may share a color, but the return arc must have the other color.
private abbrev tail (e : Fin 3) : Fin 2 := if e = 2 then 1 else 0
private abbrev head (e : Fin 3) : Fin 2 := if e = 2 then 0 else 1
example : (∃ c : Fin 3 → Fin 2, ∀ e f, head e = tail f → c e ≠ c f) ∧
    ¬∃ c : Fin 3 → Fin 1, ∀ e f, head e = tail f → c e ≠ c f := by
  constructor
  · apply (indexed_palette_iff tail head 2).mpr
    exact ⟨fun v => {v}, by decide +kernel⟩
  · rintro ⟨c, proper⟩; exact proper 0 2 (by decide) (Subsingleton.elim ..)
