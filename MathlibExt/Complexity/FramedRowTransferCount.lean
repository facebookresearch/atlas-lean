/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Row transfers for fixed-orientation colored tiles -/

@[expose] public section
namespace TileTransfer

/-- **Colors on the four oriented edges of a tile type.**
A catalogue maps each reusable type identifier to such a record. Distinct type identifiers
remain distinguishable placements even when all four recorded colors coincide.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.5.3, framed domino game, pp. 222–223,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. These are the four
fixed-orientation tile edge labels from the framed game. -/
structure Colors (C : Type*) where
  west : C
  east : C
  north : C
  south : C

/-- **List the rows that fit the incoming color vector and both side colors.**
Use positive width $k+1$. A row assigns one catalogue identifier to each column. Test its
first and last outside edges and all $k$ internal horizontal seams; its bottom colors will
be passed as the incoming vector for the next row.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.5.3, framed domino game, pp. 222–223,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. These are the
source's adjacency and frame conditions local to a single row. -/
def rows {T C : Type*} [Fintype T] [DecidableEq C] (cat : T → Colors C) (k : Nat)
    (side : C × C) (top : Fin (k + 1) → C) : Finset (Fin (k + 1) → T) :=
  Finset.univ.filter fun r => (cat (r 0)).west=side.1 ∧ (cat (r (Fin.last k))).east=side.2 ∧
    (∀ i, (cat (r i)).north=top i) ∧ ∀ j : Fin k, (cat (r j.castSucc)).east=(cat (r j.succ)).west

/-- **Count the labelled placements row by row with a prescribed final boundary.**
One pair of side colors is provided for each row. When there are no rows left the count
is one exactly when the current boundary is already the prescribed bottom. Otherwise
choose a legal row and sum the completion counts for its outgoing boundary.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.5.3, framed domino game, pp. 222–223,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This enumeration
counts solutions of a fixed-width rectangular version of the frame. -/
def ways {T C : Type*} [Fintype T] [DecidableEq C] (cat : T → Colors C) (k : Nat) :
    List (C × C) → (Fin (k + 1) → C) → (Fin (k + 1) → C) → Nat
  | [],a,b => if a=b then 1 else 0
  | s::ss,a,b => ∑ r ∈ rows cat k s a, ways cat k ss (fun i => (cat (r i)).south) b

/-- **A strip cut composes the two boundary counts by natural-number matrix multiplication.**
For a finite color alphabet, count placements in two vertically adjacent strips with
prescribed outer boundaries. For each possible intermediate color vector multiply its two
strip counts and then sum. The one-row entries count exactly the rows whose bottom edges
match the requested vector. No extra multiplicity arises from the interface color labels,
which are fixed by the chosen rows. A zero-row strip acts as the identity transfer.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.5.3, framed domino game, pp. 222–223,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The book describes a
framed tiling decision problem. The row-count formula and rectangular strip composition are
supplied here, not attributed as a complexity bound. -/
theorem cut {T C : Type*} [Fintype T] [Fintype C] [DecidableEq C] (cat : T → Colors C) (k : Nat)
    (left right : List (C × C)) (a b : Fin (k + 1) → C) (s : C × C) :
    ways cat k (left++right) a b = ∑ mid, ways cat k left a mid * ways cat k right mid b ∧
    ways cat k [s] a b =
      ((rows cat k s a).filter (fun r => (fun i => (cat (r i)).south)=b)).card := by
  classical
  constructor
  · induction left generalizing a with
    | nil => simp [ways]
    | cons p ps ih =>
      simp only [List.cons_append,ways,Finset.sum_mul]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ => ih _
  · simp only [ways,Finset.card_filter]

end TileTransfer
