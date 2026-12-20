/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BoutonNim
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Zeroing moves on both parities of a staircase -/

@[expose] public section
namespace MathlibExt.GameTheory.StaircaseReplies

open Finset

private abbrev total (o : List ℕ) := o.foldl Nat.xor 0

private theorem cons_total (x : ℕ) (l : List ℕ) : total (x::l) = x ^^^ total l := by
  let _ : Std.Associative Nat.xor := ⟨Nat.xor_assoc⟩
  have h := List.foldl_assoc (op := Nat.xor) (l := l) (a₁ := x) (a₂ := 0)
  simpa [total] using h

private theorem replace_xor (o : List ℕ) (i : ℕ) (hi : i < o.length) (y : ℕ) :
    total (o.set i y) = (total o ^^^ o[i]) ^^^ y := by
  induction o generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp only [List.set_cons_zero, cons_total, List.getElem_cons_zero]
              rw [Nat.xor_comm x (total xs), Nat.xor_assoc (total xs) x x]
              simp [Nat.xor_comm]
    | succ k =>
      simp only [List.set_cons_succ, cons_total, List.getElem_cons_succ]
      rw [ih k (by simpa using hi)]; simp only [Nat.xor_assoc]

private theorem zero_iff (x y : ℕ) : x ^^^ y = 0 ↔ x=y := by
  constructor
  · intro h; have k := congrArg (fun n : ℕ => x ^^^ n) h
    simpa [← Nat.xor_assoc] using k.symm
  · rintro rfl; exact Nat.xor_self _

/-- **Replacement sizes for an odd step.** `replacements x e` is the set of sizes $y$ with
$0\le y\le x+e$ and $y\ne x$. In the intended staircase reading, which this module does not
formalize, $x$ is the stock of an odd stair and $e$ the stock of the even stair just above it
(zero for a missing top stair); smaller $y$ then corresponds to removing coins from the odd
stair and larger $y$ to depositing coins from above.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 1.a, p. 20, gives the staircase move.
The finite replacement-size encoding, distinguishing the two directions, is defined here. -/
def replacements (x e : ℕ) := (range (x + e + 1)).erase x

/-- **Exactly one zeroing replacement at each index.** Let $o$ be a list of natural numbers,
$i$ a valid index and $X$ the XOR of the entire list. Replacing its $i$th entry by $y$ gives
zero XOR exactly when $y=X\mathbin{\rm xor}o_i$. For a natural number $e$, that target lies in
`replacements` $o_i$ $e$ precisely when $X≠0$ and the target is at most $o_i+e$; it may exceed
$o_i$. In the staircase reading (not formalized here), $o$ lists the odd-step stocks and $e$ is
the even stock above step $i$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 1.a, p. 20, asks for the losing-position
criterion. The proof of Theorem 1.1.12 (Bouton's theorem), p. 18, replaces one pile $x_i$ by
$x_i\mathbin{\rm xor}s$, where $s$ is the nim-sum, to reach nim-sum zero. -/
theorem target (o : List ℕ) (i : Fin o.length) (e y : ℕ) :
    let X := o.foldl Nat.xor 0; let z := X ^^^ o[i.val]
    ((o.set i.val y).foldl Nat.xor 0 = 0 ↔ y=z) ∧
    (z ∈ replacements o[i.val] e ↔ X ≠ 0 ∧ z ≤ o[i.val]+e) := by
  intro X z
  have t : total (o.set i.val y) = z ^^^ y := replace_xor o i.val i.isLt y
  have same : z = o[i.val] ↔ X = 0 := by
    constructor
    · intro h; have k := congrArg (fun u => u ^^^ o[i.val]) h
      change (X ^^^ o[i.val]) ^^^ o[i.val] = o[i.val] ^^^ o[i.val] at k
      simpa [Nat.xor_assoc] using k
    · intro h; change X ^^^ o[i.val] = _; rw [h, Nat.zero_xor]
  constructor
  · change total (o.set i.val y)=0 ↔ y=z; rw [t, zero_iff, eq_comm]
  · simp [replacements, not_congr same]

/-- **Number and existence of zeroing replacements.** Let $o$ be a list of natural numbers
with XOR $X$, and $e_i$ a natural number for each index $i$. Count the pairs of an index $i$
and a $y$ in `replacements` $o_i$ $e_i$ for which replacing $o_i$ by $y$ gives zero XOR. This
count is the number of indices with $X≠0$ and $X\mathbin{\rm xor}o_i\le o_i+e_i$. If $X≠0$,
some index has such a replacement below $o_i$, whatever the $e_i$; if $X=0$, there is none.
Read as staircase Nim, which this module does not formalize, these are the moves to zero odd
nim-sum; the source's Exercise 1.a characterizes the P-positions by zero odd nim-sum, and this
module does not prove that characterization.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 1.a, p. 20, asks about zero odd XOR.
The shrinking replacement for a nonzero nim-sum is in the proof of Theorem 1.1.12 (Bouton's
theorem), p. 18. -/
theorem reply_count (o : List ℕ) (e : Fin o.length → ℕ) :
    let X := o.foldl Nat.xor 0
    let Z := fun i : Fin o.length => X ^^^ o[i.val]
    let good := fun i : Fin o.length => (replacements o[i.val] (e i)).filter
      (fun y => (o.set i.val y).foldl Nat.xor 0 = 0)
    (∑ i, (good i).card) = (univ.filter fun i => X ≠ 0 ∧ Z i ≤ o[i.val]+e i).card ∧
    (X ≠ 0 → ∃ i, Z i < o[i.val] ∧ Z i ∈ good i) ∧ (X = 0 → ∀ i, good i=∅) := by
  intro X Z good
  have mem (i : Fin o.length) (y : ℕ) : y ∈ good i ↔
      y=Z i ∧ X ≠ 0 ∧ Z i ≤ o[i.val]+e i := by
    change y ∈ Finset.filter _ _ ↔ _; rw [mem_filter, (target o i (e i) y).1]
    constructor
    · rintro ⟨h, rfl⟩; exact ⟨rfl, (target o i (e i) (Z i)).2.1 h⟩
    · rintro ⟨rfl, h⟩; exact ⟨(target o i (e i) (Z i)).2.2 h, rfl⟩
  have single (i : Fin o.length) : good i = if X ≠ 0 ∧ Z i ≤ o[i.val]+e i then {Z i} else ∅ := by
    ext y; rw [mem]; split_ifs with c <;> simp_all
  constructor
  · rw [card_filter]; apply sum_congr rfl; intro i _
    rw [single]; split_ifs <;> simp
  constructor
  · intro h
    obtain ⟨i, y, smaller, zero⟩ := (MetaMathlibExt.BoutonNim.bouton_nim_p_positions o).2 h
    have eq := (target o i (e i) y).1.1 zero; change y=Z i at eq
    change y < o[i.val] at smaller; rw [eq] at smaller
    exact ⟨i, smaller, (mem i _).2 ⟨rfl, h, by omega⟩⟩
  · intro h i; simp [single, h]

end MathlibExt.GameTheory.StaircaseReplies
