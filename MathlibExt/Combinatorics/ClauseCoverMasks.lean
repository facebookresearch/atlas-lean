/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-!
# Cycle covers with prescribed marked arcs in a four-vertex clause component

Number the outer vertices along the directed marked cycle: top, lower left, lower
right (indices 0, 1, 2); vertex 3 is the center. Each outer vertex connects in both directions
to the center. The lower two vertices also have unmarked arcs in both directions. In particular
there are two distinct arcs from 1 to 2. A permutation of successors alone does not distinguish
those arcs; a cover records the marked choices as well.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, 8 January 2007
joint author draft, clause component described on p. 176 and drawn in Figure 9.3, p. 177,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Only the unsigned four-vertex clause
component is studied here, not the separate signed exclusive-or component or a hardness result.
-/

public section

namespace Combinatorics.ClauseCovers

open Finset Equiv

private abbrev Mask := Bool × Bool × Bool

private def ordinary (i j : Fin 4) :=
  ((i == 3) != (j == 3)) || (i == 1 && j == 2) || (i == 2 && j == 1)

private def marked (i j : Fin 4) :=
  (i == 0 && j == 1) || (i == 1 && j == 2) || (i == 2 && j == 0)

private def takeArc (m : Mask) : Fin 4 → Bool := ![m.1, m.2.1, m.2.2, false]

/-- **Completions of a prescribed mask of three external arcs.**
Fix a Boolean triple in the order top-to-left, left-to-right, right-to-top. A completion is a
permutation of the four successors using each chosen marked arc and only unmarked arcs at
other vertices. A marked and an unmarked parallel arc remain different choices even when
they induce the same permutation.

Source: Arora and Barak, 8 January 2007 draft, clause component, pp. 176–177, Figure 9.3,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The vertex and mask order specify an
explicit indexing of the drawing. -/
def completions (m : Bool × Bool × Bool) : Finset (Perm (Fin 4)) :=
  univ.filter fun p ↦ ∀ i, (if takeArc m i then marked i (p i) else ordinary i (p i)) = true

/-- **Every proper port mask has one completion, and the full mask has none.**
All unmarked arcs have unit weight. For each fixed choice of marked arcs, the number of
compatible directed cycle covers is one except at the all-true choice, where it is zero.
Thus the gadget distinguishes every proper mask, including the empty one, without relying
on cancellation between covers of opposite signs.

Source: Arora and Barak, 8 January 2007 draft, clause component, pp. 176–177, Figure 9.3,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the proper-subset uniqueness
claim in the description, checked on the pictured multigraph. -/
theorem mask_count (m : Bool × Bool × Bool) :
    (completions m).card = if m = (true, true, true) then 0 else 1 := by
  revert m; decide

/-- **Adjacency matrix with three independently weighted marked arcs.**
Give the directed marked arcs weights $a,b,c$ and leave the unmarked arcs at weight one.
Rows are sources, columns are targets. Consequently the entry from 1 to 2 is $1+b$;
replacing it by $b$ would delete the parallel ordinary arc.

Source: Arora and Barak, 8 January 2007 draft, Figure 9.3, p. 177,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The figure supplies the directed arcs;
independent semiring weights track the marked choices in the permanent. -/
def adjacency {R : Type*} [CommSemiring R] (a b c : R) : Matrix (Fin 4) (Fin 4) R :=
  fun i j ↦ (if ordinary i j then 1 else 0) + (if marked i j then ![a, b, c, 0] i else 0)

private def monomial {R : Type*} [CommSemiring R] (a b c : R) (m : Mask) :=
  (if m.1 then a else 1) * (if m.2.1 then b else 1) * (if m.2.2 then c else 1)

private theorem row_expand {R : Type*} [CommSemiring R] (a b c : R) (p : Perm (Fin 4)) :
    (∏ i, adjacency a b c i (p i)) = ∑ m : Mask,
      if p ∈ completions m then monomial a b c m else 0 := by
  let u (i : Fin 4) : R := if ordinary i (p i) then 1 else 0
  let w (i : Fin 4) : R := if marked i (p i) then 1 else 0
  let v (i : Fin 4) := (![a, b, c, 0] : Fin 4 → R) i
  have cell (i) : adjacency a b c i (p i) = u i + w i * v i := by
    dsimp [adjacency, u, w, v]; split <;> simp
  have piece (m : Mask) : (if p ∈ completions m then monomial a b c m else 0) =
      (∏ i, if takeArc m i then w i else u i) * monomial a b c m := by
    have he (i) : (if takeArc m i then w i else u i) =
        if (if takeArc m i then marked i (p i) else ordinary i (p i)) then (1 : R) else 0 := by
      cases takeArc m i <;> simp [u, w]
    simp_rw [he]; rw [prod_boole]; simp only [mem_univ, true_imp_iff, completions, mem_filter,
      true_and, ite_mul, one_mul, zero_mul]
  simp_rw [cell, piece]
  simp [Fin.prod_univ_succ, Fintype.sum_prod_type, takeArc, v, monomial]
  ring

/-- **The permanent is the sum of exactly the seven proper mask monomials.**
For arbitrary marked weights in a commutative semiring, the permanent is
$1+a+b+c+ab+ac+bc$. The result is subtraction-free, so it is valid even when subtraction
is unavailable. In particular there is no term $abc$ and no multiplicity factor on any
proper-mask term.

Source: Arora and Barak, 8 January 2007 draft, pp. 176–177, Figure 9.3,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source counts completions for
prescribed subsets; the weighted generating identity combines those counts by distributivity. -/
theorem weighted_permanent {R : Type*} [CommSemiring R] (a b c : R) :
    (adjacency a b c).permanent = 1 + a + b + c + a * b + a * c + b * c := by
  rw [← Matrix.permanent_transpose]; change (∑ p : Perm (Fin 4), ∏ i, adjacency a b c i (p i)) = _
  simp_rw [row_expand]; rw [sum_comm]
  simp_rw [Fintype.sum_ite_mem, sum_const, mask_count]
  simp [Fintype.sum_prod_type, monomial]; ring

/-- **An allowed boundary assignment extends uniquely across disjoint clause components.**
For a finite family of copies, allow any finite set of joint three-bit boundary assignments,
including assignments coupled across copies. The number of completions with an allowed boundary
is exactly the number of allowed assignments that use a proper mask at every copy. The boundary
is part of the counted object: a successor permutation alone cannot identify parallel arcs.

Source: Arora and Barak, 8 January 2007 draft, pp. 176–177, Figure 9.3,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source states uniqueness for each
proper subset of the three arcs at one clause. Multiplying these local counts for fixed joint
masks is the finite-family consequence here; there are no inter-component edges in this count. -/
theorem family_count {J : Type*} [Fintype J] [DecidableEq J]
    (allowed : Finset (J → Bool × Bool × Bool)) :
    (∑ m ∈ allowed, (Fintype.piFinset fun j ↦ completions (m j)).card) =
      (allowed.filter (fun m ↦ ∀ j, m j ≠ (true, true, true))).card := by
  have localCount (m : Bool × Bool × Bool) : (completions m).card =
      if m ≠ (true, true, true) then 1 else 0 := by rw [mask_count]; split <;> simp_all
  simp only [Fintype.card_piFinset, localCount, prod_boole, mem_univ, true_imp_iff, sum_boole,
    Nat.cast_id]

end Combinatorics.ClauseCovers
