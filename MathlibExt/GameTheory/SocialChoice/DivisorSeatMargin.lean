/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! # Transfer distance to a change in a highest-averages allocation -/

@[expose] public section
namespace MathlibExt.GameTheory.DivisorSeatMargin
open Finset

/-- **Moving a prescribed number of party votes.** An electorate casts one vote per person.
One transfer decreases a nonempty donor tally by one and increases a different party's
tally by one. A path of length $k$ is any sequence of $k$ such transfers; it may change
which party donates or receives at each step and it never creates or deletes a vote.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 13.8, p. 231, asks about a group's
representation in a multi-seat election. The party-tally transfer paths are defined here. -/
inductive Path {I : Type*} [DecidableEq I] : (I → ℕ) → ℕ → (I → ℕ) → Prop
  | nil (v) : Path v 0 v
  | step {v u k} (pre : Path v k u) (i j : I) (ne : i ≠ j) (pos : 0 < u i) :
      Path v (k + 1) (fun a => if a=i then u a - 1 else if a=j then u a + 1 else u a)

private theorem drift {I : Type*} [DecidableEq I] {v u : I → ℕ} {k : ℕ} (p : Path v k u) (a) :
    v a ≤ u a + k ∧ u a ≤ v a + k := by
  induction p with
  | nil => omega
  | step _ i j ne pos ih => dsimp only; split_ifs <;> omega

private theorem shift {I : Type*} [DecidableEq I] (v : I → ℕ) (i j : I) (ne : i ≠ j)
    (k) (cap : k ≤ v i) : ∃ u, Path v k u ∧ u i + k=v i ∧ u j=v j + k := by
  induction k with
  | zero => exact ⟨v,.nil _, by omega, by omega⟩
  | succ k ih =>
    obtain ⟨u, h, a, b⟩ := ih (by omega); refine ⟨_, h.step i j ne (by omega), ?_, ?_⟩ <;>
      simp only [ite_true, ne.symm, ite_false] <;> omega

/-- **Exact robustness margin of a divisor seat vector.** Let $s_i$ be the seats held by
party $i$ and $v_i$ its integer vote count. Among positive seat counts, the weakest accepted
quotient at $i$ is $v_i/s_i$; the next available quotient at $j$ is $v_j/(s_j+1)$. Keep the
allocation when these tie. Assume all seated parties have a vote, the original allocation
is valid, and some seated party has a distinct rival. The fewest transfers making it invalid
is the minimum, over such ordered pairs, of one plus the integer quotient of
$v_i(s_j+1)-v_js_i$ by $s_i+s_j+1$. Here the numerator is nonnegative by validity. All the
votes in a minimum campaign may be moved from a single seated party to a single rival.
The total number of seats is fixed; this criterion changes the allocation only on a strict
quotient crossing, not on a discretionary cutoff tie.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 13.8, p. 231, asks about representation
under cumulative voting. The transfer margin for the distinct divisor rule is proved here. -/
theorem margin {I : Type*} [Fintype I] [DecidableEq I] (v s : I → ℕ)
    (votes : ∀ i, 0 < s i → 0 < v i) (witness : ∃ i j, 0 < s i ∧ i ≠ j) :
    let E := (univ : Finset (I × I)).filter fun e => 0 < s e.1 ∧ e.1 ≠ e.2
    let valid := fun w : I → ℕ => ∀ i j, 0 < s i → i ≠ j → w j * s i ≤ w i * (s j + 1)
    let price := fun e : I × I => (v e.1 * (s e.2 + 1) - v e.2 * s e.1) / (s e.1 + s e.2 + 1) + 1
    valid v → ∃ d, (∃ e ∈ E, d=price e) ∧ (∀ e ∈ E, d ≤ price e) ∧
      IsLeast {k | ∃ w, Path v k w ∧ ¬valid w} d := by
  classical
  intro E valid price start
  have inhabited : E.Nonempty := by
    obtain ⟨i, j, h, ne⟩ := witness; exact ⟨(i, j), mem_filter.mpr ⟨mem_univ _, h, ne⟩⟩
  obtain ⟨e, em, best⟩ := exists_min_image E price inhabited
  have cross (i j) (hs : 0 < s i) (ne : i ≠ j) k : price (i, j) ≤ k ↔
      v i * (s j + 1) < v j * s i + k * (s i + s j + 1) := by
    have gap := start i j hs ne; dsimp [price]
    rw [Nat.succ_le_iff, Nat.div_lt_iff_lt_mul (by omega)]
    omega
  have afford i j (hs : 0 < s i) (ne : i ≠ j) : price (i, j) ≤ v i := by
    apply (cross i j hs ne _).2
    have h := Nat.mul_pos (votes i hs) hs; nlinarith
  refine ⟨price e,⟨e, em, rfl⟩, best,⟨?_, ?_⟩⟩
  · obtain ⟨i, j⟩ := e; obtain ⟨h, ne⟩ := (mem_filter.mp em).2
    obtain ⟨u, p, loss, win⟩ := shift v i j ne (price (i, j)) (afford i j h ne)
    refine ⟨u, p, fun good => ?_⟩; have bad := (cross i j h ne _).1 le_rfl
    have z := good i j h ne; rw [win] at z; rw [← loss] at bad; nlinarith
  · rintro k ⟨u, p, notOK⟩; change ¬ (∀ i j, 0 < s i → i ≠ j → u j * s i ≤ u i * (s j + 1)) at notOK
    push Not at notOK; obtain ⟨i, j, hs, ne, lt⟩ := notOK
    apply (best (i, j) (mem_filter.mpr ⟨mem_univ _, hs, ne⟩)).trans ((cross i j hs ne k).2 ?_)
    have lo := Nat.mul_le_mul_right (s j + 1) (drift p i).1
    have hi := Nat.mul_le_mul_right (s i) (drift p j).2; nlinarith

end MathlibExt.GameTheory.DivisorSeatMargin
