/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.Set.Defs

/-!
# Bordered domino systems

A bordered domino system has a finite set of tiles, horizontal and vertical matching relations on
the tiles, and four sets of tiles allowed on the right, left, top and bottom borders. A solution
fills a nonempty rectangle of chosen width and height with tiles so that horizontally and
vertically adjacent tiles match and the tiles on each side of the rectangle are allowed there.
-/

@[expose] public section

namespace Cslib.Decidability.BorderedDomino

/-- **Bordered domino systems.** A bordered domino system `(S, H, V, R, L, U, B)` consists of a
finite type `S` of tiles, horizontal and vertical matching relations `H` and `V` on `S`, and sets
`R`, `L`, `U` and `B` of tiles allowed on the right, left, top and bottom borders. The relations
are ordered: `H a b` means that `(a, b)` belongs to `H ⊆ S × S`, with `a` on the left and `b` on
the right, and `V a b` means that `(a, b)` belongs to `V ⊆ S × S`, with `a` below `b`.

A solution is a width `w`, a height `h`, both positive integers (elements of `ℕ+`), and an
assignment `τ : Fin w × Fin h → S` of a tile to each cell `(i, j)` with `0 ≤ i < w` and
`0 ≤ j < h`, where column `i` is counted from the left and row `j` from the bottom.
`IsSolution H V R L U B w h τ` says that `(w, h, τ)` is a solution:
* `H (τ (i, j)) (τ (i + 1, j))` for all `i` and `j` with `i + 1 < w` and `j < h`;
* `V (τ (i, j)) (τ (i, j + 1))` for all `i` and `j` with `i < w` and `j + 1 < h`;
* `τ (0, j) ∈ L` and `τ (w - 1, j) ∈ R` for all `j < h`;
* `τ (i, 0) ∈ B` and `τ (i, h - 1) ∈ U` for all `i < w`.

A tile in a corner must meet both of its side conditions. For `w = 1` there is no horizontal pair
and the only column is both the left and the right border, and likewise for `h = 1`. The width and
the height belong to the solution, not to the system. The finiteness of `S` (the argument `_hS`)
is part of the definition of a bordered domino system; the solution condition does not use it.

Source: C. Lutz, D. Walther and F. Wolter, “Conservative Extensions in Expressive Description
Logics”, Proceedings of IJCAI 2007, pp. 453–458, §4, Definition 16, pp. 457–458, for the finite
set of tiles, the ordered matching relations, the four border sets and solutions as triples of a
width, a height and an assignment. The source does not state the index ranges in this form: here
every condition refers to cells of the `w × h` rectangle, the right border is column `w - 1`, the
top border is row `h - 1`, and `w` and `h` are positive. -/
def IsSolution {S : Type*} [_hS : Finite S] (H V : S → S → Prop) (R L U B : Set S)
    (w h : ℕ+) (τ : Fin w × Fin h → S) : Prop :=
  (∀ (i : Fin w) (j : Fin h) (hi : (i : ℕ) + 1 < w), H (τ (i, j)) (τ (⟨i + 1, hi⟩, j))) ∧
    (∀ (i : Fin w) (j : Fin h) (hj : (j : ℕ) + 1 < h), V (τ (i, j)) (τ (i, ⟨j + 1, hj⟩))) ∧
    (∀ j : Fin h,
      τ (⟨0, w.pos⟩, j) ∈ L ∧ τ (⟨(w : ℕ) - 1, Nat.sub_one_lt w.ne_zero⟩, j) ∈ R) ∧
    ∀ i : Fin w,
      τ (i, ⟨0, h.pos⟩) ∈ B ∧ τ (i, ⟨(h : ℕ) - 1, Nat.sub_one_lt h.ne_zero⟩) ∈ U

end Cslib.Decidability.BorderedDomino
