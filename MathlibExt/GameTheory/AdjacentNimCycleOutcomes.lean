/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Indexes
import Mathlib.Tactic.IntervalCases
/-!
# Adjacent Nim on a directed circuit

The current heap is first in the list. The remaining entries follow the orientation of the
circuit. Only emptying the *last* heap ends play: deleting any other heap splices its neighbors.
-/

@[expose] public section

namespace MathlibExt.GameTheory.AdjacentNim

/-- **Next circuit after a removal.** Let $t$ list the heaps following the current one. If its
new weight is zero, delete it; if a positive weight $r$ remains, place that weight at the back
of $t$. In either case the next surviving heap becomes current.

Source: Éric Duchêne and Gabriel Renault, [*Vertex Nim played on graphs*](https://arxiv.org/pdf/1208.0722v1),
arXiv:1208.0722v1, 3 August 2012, Definition 2 and §2, directed circuits. -/
def after (t : List ℕ) : ℕ → List ℕ
  | 0 => t
  | r + 1 => t ++ [r + 1]

/-- **Normal-play winner in cyclic order.** For a circuit represented by a list of positive
weights, `Wins` means that the player on turn can force the last move. At the head of weight
$a$ that player chooses any residual $r<a$; only a positive residual is retained for a later
lap. The empty list has no winning move.

Source: Éric Duchêne and Gabriel Renault, [*Vertex Nim played on graphs*](https://arxiv.org/pdf/1208.0722v1),
arXiv:1208.0722v1, 3 August 2012, Definition 2 and §2, remove-then-move play. -/
def Wins : List ℕ → Prop
  | [] => False
  | a :: t => ∃ r : Fin a, ¬ Wins (after t r.val)
termination_by p => p.sum
decreasing_by
  obtain ⟨r, hr⟩ := r
  cases r <;> simp [after] <;> omega

/-- **Terminal circuit.** With no surviving vertex the player on turn loses under normal play.

Source: Éric Duchêne and Gabriel Renault, [*Vertex Nim played on graphs*](https://arxiv.org/pdf/1208.0722v1),
arXiv:1208.0722v1, 3 August 2012, Definition 2, termination convention. -/
theorem not_wins_nil : ¬ Wins [] := by rw [Wins]; exact id

/-- **Winning move at the current heap.** At a heap of size $a$ with the successors listed
in $t$, a win requires, and is guaranteed by, a legal residual $r<a$ that leaves the opponent
without a forced win on the rotated or shortened circuit.

Source: Éric Duchêne and Gabriel Renault, [*Vertex Nim played on graphs*](https://arxiv.org/pdf/1208.0722v1),
arXiv:1208.0722v1, 3 August 2012, Definition 2, legal moves specialized to the circuit. -/
theorem wins_cons (a : ℕ) (t : List ℕ) : Wins (a :: t) ↔ ∃ r < a, ¬ Wins (after t r) := by
  rw [Wins]
  exact ⟨fun ⟨⟨r, hr⟩, h⟩ => ⟨r, hr, h⟩, fun ⟨r, hr, h⟩ => ⟨⟨r, hr⟩, h⟩⟩

private lemma forall_snoc {P : ℕ → Prop} {t : List ℕ} {r : ℕ} (ht : ∀ x ∈ t, P x) (hr : P r) :
    ∀ x ∈ t ++ [r], P x := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact ht x h
  · simpa only [List.mem_singleton.mp h] using hr

private abbrev Tall (l : List ℕ) := ∀ x ∈ l, 1 < x

private lemma clear {a : ℕ} {t : List ℕ} (ha : 0 < a) (ht : ¬ Wins t) : Wins (a :: t) := by
  rw [wins_cons]; exact ⟨0, ha, ht⟩

private lemma leave_one {a : ℕ} {t : List ℕ} (ha : 1 < a) (ht : ¬ Wins (t ++ [1])) :
    Wins (a :: t) := by rw [wins_cons]; exact ⟨1, ha, ht⟩

private lemma unit_loses {t : List ℕ} (h : Wins t) : ¬ Wins (1 :: t) := by
  rw [wins_cons]
  rintro ⟨r, hr, hn⟩
  obtain rfl : r = 0 := by omega
  exact hn h

-- On the return lap the current player clears each non-unit heap; the opponent's replies
-- are forced unit deletions. `pairs` stores the positive residuals with an offset of one.
private def pairs : List ℕ → List ℕ
  | [] => []
  | a :: l => (a + 1) :: 1 :: pairs l

private lemma pairs_append (l : List ℕ) (r : ℕ) :
    pairs (l ++ [r]) = pairs l ++ [r + 1, 1] := by induction l <;> simp_all [pairs]

private lemma return_lap (l : List ℕ) (z : ℕ) : Wins (pairs l ++ [z + 1]) := by
  induction l with
  | nil => exact clear (by omega) (by simp [Wins])
  | cons a l ih => exact clear (by omega) (unit_loses ih)

-- The opening has already marked its vertex with one. Process the remaining large heaps in
-- pairs, keeping the residuals beyond the marker. The final pair leaves just one unpaired heap.
private lemma marked_loses (p l : List ℕ) (hp : Tall p) (hlen : 2 ≤ p.length)
    (he : p.length % 2 = 0) : ¬ Wins (p ++ 1 :: pairs l) := by
  cases p with
  | nil => simp at hlen
  | cons a p =>
    cases p with
    | nil => simp at hlen
    | cons b t =>
      have hb : 1 < b := hp b (by simp)
      have ht : Tall t := fun x hx => hp x (by simp [hx])
      simp only [List.length_cons] at he hlen
      simp only [List.cons_append]
      rw [wins_cons]; rintro ⟨r, _, h⟩; apply h
      by_cases hempty : t = []
      · subst t
        cases r with
        | zero => exact leave_one hb (unit_loses (return_lap l 0))
        | succ r => exact clear (by omega) (unit_loses (return_lap l r))
      · have htlen : 0 < t.length := List.length_pos_iff.mpr hempty
        cases r with
        | zero => exact clear (by omega) (marked_loses t l ht (by omega) (by omega))
        | succ r =>
          apply leave_one hb
          have ih := marked_loses t (l ++ [r]) ht (by omega) (by omega)
          simpa [after, pairs_append, List.append_assoc] using ih
termination_by p.length

/-- **Odd circuits with all heaps above one.** For at least three vertices in cyclic play
order, if their number is odd and each heap holds at least two tokens, the player who starts
can force the final removal.

Source: Éric Duchêne and Gabriel Renault, [*Vertex Nim played on graphs*](https://arxiv.org/pdf/1208.0722v1),
arXiv:1208.0722v1, 3 August 2012, §2, Theorem 3, odd-length case. -/
theorem wins_of_odd (p : List ℕ) (hw : ∀ x ∈ p, 1 < x) (hn : 3 ≤ p.length)
    (ho : p.length % 2 = 1) : Wins p := by
  cases p with
  | nil => simp at hn
  | cons a t =>
    simp only [List.length_cons] at hn ho
    exact leave_one (hw a (by simp)) (marked_loses t [] (fun x hx => hw x (by simp [hx]))
      (by omega) (by omega))

private lemma wins_small (t : List ℕ) (ht : Tall t) (hn : 3 ≤ t.length) (ho : t.length % 2 = 1)
    (r : ℕ) (hr : r ≤ 1) : Wins (after t r) := by
  interval_cases r
  · exact wins_of_odd t ht hn ho
  · cases t with
    | nil => simp at hn
    | cons a u =>
      simp only [List.length_cons] at hn ho
      exact clear (by have := ht a (by simp); omega) (marked_loses u []
        (fun x hx => ht x (by simp [hx])) (by omega) (by omega))

private lemma even_aux (p : List ℕ) (m : ℕ) (hm : m ∈ p) (hb : ∀ x ∈ p, m ≤ x)
    (hw : Tall p) (hn : 4 ≤ p.length) (he : p.length % 2 = 0) :
    Wins p ↔ p.idxOf m % 2 = 1 := by
  cases p with
  | nil => simp at hm
  | cons a t =>
    simp only [List.length_cons] at hn he
    have hma := hb a (by simp)
    have hmt (x) (hx : x ∈ t) := hb x (by simp [hx])
    have ht : Tall t := fun x hx => hw x (by simp [hx])
    have keep (r : ℕ) (hr : 1 < r) (ha : r < a) (u : ℕ) (hu : u ∈ t ++ [r])
        (hmin : ∀ x ∈ t ++ [r], u ≤ x) :
        Wins (after t r) ↔ (t ++ [r]).idxOf u % 2 = 1 := by
      obtain ⟨z, hz⟩ : ∃ z, r = z + 1 := ⟨r - 1, by omega⟩
      have hall : Tall (t ++ [r]) := forall_snoc ht hr
      have ih := even_aux (t ++ [r]) u hu hmin hall (by simp; omega) (by simp; omega)
      simpa only [hz, after] using ih
    have small (r : ℕ) (hr : r ≤ 1) := wins_small t ht (by omega) (by omega) r hr
    have lastWin (r : ℕ) (hr : 1 < r) (ha : r < a) (hl : ∀ x ∈ t, r < x) : Wins (after t r) := by
      have hnot : r ∉ t := fun h => (hl r h).false
      apply (keep r hr ha r (by simp) (forall_snoc (fun x hx => (hl x hx).le) le_rfl)).mpr
      simp [List.idxOf_append_of_notMem hnot]; omega
    by_cases ham : a = m
    · subst a
      simp only [List.idxOf_cons_self, Nat.zero_mod, Nat.zero_ne_one, iff_false]
      rw [wins_cons]; rintro ⟨r, hr, h⟩; apply h
      by_cases hs : r ≤ 1
      · exact small r hs
      · exact lastWin r (by omega) hr (fun x hx => hr.trans_le (hmt x hx))
    · have hm' : m ∈ t := (List.mem_cons.mp hm).resolve_left (Ne.symm ham)
      have stable (r : ℕ) (hr : m ≤ r) (ha : r < a) :
          Wins (after t r) ↔ t.idxOf m % 2 = 1 := by
        have hmin : ∀ x ∈ t ++ [r], m ≤ x := forall_snoc hmt hr
        simpa only [List.idxOf_append_of_mem hm'] using
          keep r (lt_of_lt_of_le (hw m hm) hr) ha m (by simp [hm']) hmin
      rw [List.idxOf_cons_ne _ ham, wins_cons]
      constructor
      · rintro ⟨r, hr, hrlose⟩
        by_cases hs : r ≤ 1
        · exact (hrlose (small r hs)).elim
        by_cases hl : r < m
        · exact (hrlose (lastWin r (by omega) hr (fun x hx => hl.trans_le (hmt x hx)))).elim
        have := mt (stable r (by omega) hr).mpr hrlose
        omega
      · intro h
        have hpos := hw m hm
        refine ⟨a - 1, by omega, fun hwin => ?_⟩
        have := (stable (a - 1) (by omega) (by omega)).mp hwin
        omega
termination_by p.sum
decreasing_by simp_all [List.sum_append]; omega

/-- **Even circuits and the first minimum.** Let $p$ list the weights in directed play order,
starting at the current heap. Assume an even number of vertices, at least three, and every
weight greater than one. Write $m$ for the minimum weight. The starting player wins exactly
when the earliest occurrence of $m$ has even one-based index: the zero-based list index plus
one is divisible by two. Later ties do not affect the criterion.

Source: Éric Duchêne and Gabriel Renault, [*Vertex Nim played on graphs*](https://arxiv.org/pdf/1208.0722v1),
arXiv:1208.0722v1, 3 August 2012, §2, Theorem 3, even-length case. -/
theorem wins_iff_first_min_even (p : List ℕ) (m : ℕ) (hm : p.min? = some m)
    (hw : ∀ x ∈ p, 1 < x) (hn : 3 ≤ p.length) (he : p.length % 2 = 0) :
    Wins p ↔ (p.idxOf m + 1) % 2 = 0 := by
  obtain ⟨hmem, hmin⟩ := List.min?_eq_some_iff.mp hm
  rw [even_aux p m hmem hmin hw (by omega) he]; omega

end MathlibExt.GameTheory.AdjacentNim
