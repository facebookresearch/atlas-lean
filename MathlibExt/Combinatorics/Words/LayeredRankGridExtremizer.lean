/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! # A sharp rectangular grid for monotone subsequences -/

@[expose] public section
namespace RankGrid

/-- **Compare positions by row first, then from left to right within a row.**
Every cell occurs exactly once in this reading order. A subsequence is represented by
its list of chosen cells in strictly increasing position order.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§1.3.5, Theorem 1.3.10 and proof, pp. 12–13,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This supplies the
position order used for a rectangular sharpness example. -/
def earlier {r c : Nat} (p q : Fin r × Fin c) : Prop := p.1<q.1 ∨ p.1=q.1 ∧ p.2<q.2

/-- **Compare the distinct values by row first, but right to left inside each row.**
Reading these values in position order produces increasing layers of descending blocks.
This is a strict order on value labels, not a permission to reorder the input sequence.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§1.3.5, Theorem 1.3.10 and proof, pp. 12–13,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This explicit family
complements the rank-pair pigeonhole argument in the text. -/
def smaller {r c : Nat} (p q : Fin r × Fin c) : Prop := p.1<q.1 ∨ p.1=q.1 ∧ q.2<p.2

/-- **The rectangular example attains both monotone length bounds exactly.**
Take positive $r$ and $c$ and the $r\times c$ grid, with positions ordered by `earlier` and
values by `smaller`. Then: (1) every strictly increasing subsequence (cells in increasing
position and increasing value) has length at most $r$; (2) every strictly decreasing one
has length at most $c$; (3) a strictly increasing subsequence of length $r$ exists; (4) a
strictly decreasing subsequence of length $c$ exists; (5) for $rc$ distinct integers
$a_0,\dots,a_{rc-1}$, a labelling of the indices by grid cells is bijective if, for every
$i<j$, a rise $a_i<a_j$ strictly increases the first coordinate and a fall $a_j<a_i$ strictly
increases the second.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§1.3.5, Theorem 1.3.10 and proof, pp. 12–13,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source proves the
square Erdős–Szekeres bound using longest-subsequence ranks. Here the rank labels are numbered
in the reverse convention (increasing along a chain); the rectangular extremizer and the
full-grid equality case are proved here. -/
theorem extremal (r c : Nat) (hr : 0 < r) (hc : 0 < c) :
    (∀ n (s : Fin n → Fin r × Fin c), (∀ i j, i<j → earlier (s i) (s j)) →
      (∀ i j, i<j → smaller (s i) (s j)) → n ≤ r) ∧
    (∀ n (s : Fin n → Fin r × Fin c), (∀ i j, i<j → earlier (s i) (s j)) →
      (∀ i j, i<j → smaller (s j) (s i)) → n ≤ c) ∧
    (∃ s : Fin r → Fin r × Fin c, ∀ i j, i<j → earlier (s i) (s j) ∧ smaller (s i) (s j)) ∧
    (∃ s : Fin c → Fin r × Fin c, ∀ i j, i<j → earlier (s i) (s j) ∧ smaller (s j) (s i)) ∧
    ∀ (val : Fin (r*c) → Int) (rank : Fin (r*c) → Fin r × Fin c), Function.Injective val →
      (∀ i j, i<j → (val i<val j → (rank i).1<(rank j).1) ∧
        (val j<val i → (rank i).2<(rank j).2)) →
      Function.Bijective rank := by
  -- An increasing subsequence uses distinct rows; a decreasing one stays in a single row and
  -- uses distinct columns. The first column and the first row attain the two bounds.
  refine ⟨?_,?_,⟨fun i => (i,⟨0,hc⟩),fun _ _ h => ⟨Or.inl h,Or.inl h⟩⟩,
    ⟨fun j => (⟨0,hr⟩,j),fun _ _ h => ⟨Or.inr ⟨rfl,h⟩,Or.inr ⟨rfl,h⟩⟩⟩,?_⟩
  · intro n s pos inc
    have f : StrictMono (fun i => (s i).1) := by
      intro i j h; change (s i).1<(s j).1
      have a := pos i j h; have b := inc i j h; unfold earlier smaller at *; omega
    simpa using Fintype.card_le_of_injective _ f.injective
  · intro n s pos dec
    have f : StrictMono (fun i => (s i).2) := by
      intro i j h; change (s i).2<(s j).2
      have a := pos i j h; have b := dec i j h; unfold earlier smaller at *; omega
    simpa using Fintype.card_le_of_injective _ f.injective
  · intro v rank distinct law
    have sep (i j) (lt : i<j) : rank i ≠ rank j := by
      intro eq; have ne : v i ≠ v j := fun h => (ne_of_lt lt) (distinct h)
      obtain ⟨a,b⟩ := law i j lt; rw [eq] at a b; omega
    have inj : Function.Injective rank := by
      intro i j eq; rcases lt_trichotomy i j with h|h|h
      · exact (sep i j h eq).elim
      · exact h
      · exact (sep j i h eq.symm).elim
    exact (Fintype.bijective_iff_injective_and_card _).2 ⟨inj,by simp⟩

end RankGrid
