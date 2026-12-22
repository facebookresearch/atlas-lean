/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Completing pairwise results when only the last two names were withheld -/

@[expose] public section
namespace MathlibExt.GameTheory.UnreportedLastPairBox
open Finset

/-- **Rank points on one completed ballot.** The finite candidate names have a common
ordering used only to label pairs. Two distinct names $l<r$ were last on this ballot.
The disclosed prefix gives all other names distinct nonnegative integer ranks, higher
meaning preferred. Shift those ranks by two and put the missing names at zero and one.
A true completion bit places $l$ above $r$; false puts $r$ above $l$. A ballot can
contribute only one vote in each pairwise contest.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, concerns combining
ranked preferences. The truncated reports and their completion bits are specified here. -/
def points {C : Type*} [DecidableEq C] (l r : C) (w : C → ℕ) (s : Bool) (c : C) :=
  if c=l then s.toNat else if c=r then (!s).toNat else 2 + w c

/-- **The attainable pairwise counts form a full integer box.** Take any finite
candidate set and finite electorate (including an empty electorate). Each voter has
reported all but the order of two distinct final names, labeled $l_i<r_i$; prefix
ranks are distinct on the other names. For any table of desired nonnegative counts,
compare just entries $c<d$, counting who prefers $c$ to $d$. Start at the table with
all bits false. Each entry can rise by any whole number up to the count of ballots
whose missing pair is exactly $(c,d)$, independently across *all* entries, using
one simultaneous completion into strict rankings. This claim is only for ballots
that conceal one pair per voter.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, describes ranked
inputs. The joint feasible region for these truncated reports is established here. -/
theorem box {I : Type*} [Fintype I] {m : ℕ} (l r : I → Fin m)
    (labels : ∀ i, l i < r i) (w : I → Fin m → ℕ) (N : Fin m → Fin m → ℕ) :
    let valid := ∀ i, Set.InjOn (w i) {c | c≠l i ∧ c≠r i}
    let tally := fun (s : I → Bool) c d =>
      ∑ i, if points (l i) (r i) (w i) (s i) d<points (l i) (r i) (w i) (s i) c then 1 else 0
    let cells := fun c d => univ.filter (fun i => l i=c ∧ r i=d)
    valid → ((∃ s, (∀ i, Function.Injective (points (l i) (r i) (w i) (s i))) ∧
      ∀ c d, c<d → tally s c d=N c d) ↔ ∀ c d, c<d →
      let base := tally (fun _ => false) c d
      base≤N c d ∧ N c d≤base + (cells c d).card) := by
  classical
  intro valid tally cells
  have split (s : I → Bool) c d (cd : c<d) : tally s c d=tally (fun _ => false) c d+
      ((cells c d).filter (fun i => s i=true)).card := by
    dsimp [tally]; rw [card_eq_sum_ones]; dsimp [cells]
    rw [sum_filter, sum_filter,← sum_add_distrib]
    apply sum_congr rfl; intro i _; have ord := labels i
    cases val : s i <;> simp only [points, Bool.not_true, Bool.not_false, Bool.toNat_false,
      Bool.toNat_true] <;> grind
  intro distinct; constructor
  · rintro ⟨s, _, fit⟩ c d cd; rw [← fit c d cd, split s c d cd]
    exact ⟨Nat.le_add_right .., Nat.add_le_add_left (card_le_card (filter_subset ..)) _⟩
  · intro range
    have available c d (cd : c<d) := (range c d cd).2
    let target := fun c d => min ((cells c d).card) (N c d - tally (fun _ => false) c d)
    have pick c d : ∃ S : Finset I, S ⊆ cells c d ∧ S.card=target c d :=
      exists_subset_card_eq (min_le_left ..)
    choose A sub size using pick
    let s := fun i => decide (i ∈ A (l i) (r i))
    refine ⟨s, ?_, ?_⟩
    · intro i x y eq; have ne := (labels i).ne; dsimp [points] at eq
      have inj := distinct i
      cases b : s i <;> simp only [b, Bool.not_true, Bool.not_false, Bool.toNat_false,
        Bool.toNat_true] at eq <;> by_contra h <;>
        have same : w i x=w i y → x≠l i → x≠r i → y≠l i → y≠r i → False :=
          fun e a b c d => h (inj ⟨a, b⟩ ⟨c, d⟩ e) <;> grind
    · intro c d cd; rw [split s c d cd]
      have setEq : ((cells c d).filter (fun i => s i=true))=A c d := by
        ext i; simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq, cells, s]
        constructor
        · rintro ⟨⟨x, y⟩, v⟩; simpa [x, y] using v
        · intro v; have z := sub c d v; change i ∈ univ.filter _ at z
          simp only [mem_filter, mem_univ, true_and] at z; exact ⟨z, by simpa [z.1, z.2] using v⟩
      rw [setEq, size]; dsimp [target]; have v := range c d cd; omega

end MathlibExt.GameTheory.UnreportedLastPairBox
