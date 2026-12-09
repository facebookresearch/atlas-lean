/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.PenultsOfTak
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic

/-!
# Token bound for dual Impartial Tic penults

`MetaMathlibExt.impartialTic_dual_penult_card_le` bounds the number of empty
cells of an Impartial Tic penult on an `n × n` board, for `n ≥ 5`, by `4 * (n - 2)`.
Equivalently, a penult of the dual game has at most `4 * (n - 2)` tokens.
Conversely, for `n ≥ 5` every integer between `2 * n` and `4 * (n - 2)` is attained.
The constructions use the row-and-column hole criterion: every line has at least two holes,
and each hole is on a line of degree two. Block diagonal boards give the lower ranges;
a small core and two strips give the counts near the upper bound.

## References

* Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek Thanatipanonda,
  [*The Penults of Tak: Adventures in Impartial, Normal-Play, Positional Games*](https://math.colgate.edu/~integers/zg1/zg1.pdf),
  INTEGERS 25 (2025), Article G1, pp. 1–18, Propositions 4 and 5 (pp. 7–8) and
  Figures 5 and 6 (pp. 6 and 8).
-/

namespace MetaMathlibExt.impartialTic_dual_penult_card_le

private abbrev Cell (n : ℕ) := Fin n × Fin n

/-- The empty cells of `S` in row `r`, as a finset of cells. -/
private def rowHoles {n : ℕ} (S : Finset (Cell n)) (r : Fin n) : Finset (Cell n) :=
  (Finset.univ \ S).filter fun p => p.1 = r

/-- The empty cells of `S` in column `c`, as a finset of cells. -/
private def colHoles {n : ℕ} (S : Finset (Cell n)) (c : Fin n) : Finset (Cell n) :=
  (Finset.univ \ S).filter fun p => p.2 = c

private theorem rowHoles_image {n : ℕ} (S : Finset (Cell n)) (r : Fin n) :
    rowHoles S r = (Finset.univ.filter fun c => (r, c) ∉ S).image (fun c => (r, c)) := by
  ext ⟨a, b⟩
  simp only [rowHoles, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_image]
  constructor
  · rintro ⟨hnot, hr⟩
    refine ⟨b, ?_, Prod.ext hr.symm rfl⟩
    rwa [← hr]
  · rintro ⟨c, hc, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨hc, rfl⟩

private theorem rowHoles_card_eq {n : ℕ} (S : Finset (Cell n)) (r : Fin n) :
    (rowHoles S r).card = (Finset.univ.filter fun c => (r, c) ∉ S).card := by
  rw [rowHoles_image, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)]

private theorem colHoles_image {n : ℕ} (S : Finset (Cell n)) (c : Fin n) :
    colHoles S c = (Finset.univ.filter fun r => (r, c) ∉ S).image (fun r => (r, c)) := by
  ext ⟨a, b⟩
  simp only [colHoles, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_image]
  constructor
  · rintro ⟨hnot, hc⟩
    refine ⟨a, ?_, Prod.ext rfl hc.symm⟩
    rwa [← hc]
  · rintro ⟨r, hr, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact ⟨hr, rfl⟩

private theorem colHoles_card_eq {n : ℕ} (S : Finset (Cell n)) (c : Fin n) :
    (colHoles S c).card = (Finset.univ.filter fun r => (r, c) ∉ S).card := by
  rw [colHoles_image, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]

-- A line completed by two moves must contain the first move if the reply alone
-- would not complete it. Its original holes can only be the two played cells.
private theorem holes_on_completed_line {n : ℕ} {S : Finset (Cell n)} {p q : Cell n}
    (line : Fin n → Cell n) (coord : Cell n → Fin n)
    (hcoord : Function.LeftInverse coord line)
    (hfull : ∀ i, line i ∈ insert q (insert p S)) (hprev : ¬ ∀ i, line i ∈ insert q S) :
    (∃ i, line i = p) ∧ (Finset.univ.filter fun i => line i ∉ S).card ≤ 2 := by
  constructor
  · by_contra! h
    exact hprev fun i => by simpa [Finset.mem_insert, h i] using hfull i
  · suffices (Finset.univ.filter fun i => line i ∉ S) ⊆ {coord q, coord p} from
      (Finset.card_le_card this).trans Finset.card_le_two
    intro i hi
    have h := hfull i
    simp only [Finset.mem_insert, (Finset.mem_filter.mp hi).2, or_false] at h
    simpa only [Finset.mem_insert, Finset.mem_singleton, hcoord i] using
      h.imp (congrArg coord) (congrArg coord)

/-- If `p` is an empty cell of a penult, its row or its column has at most two
empty cells: the reply to playing `p` completes a row or a column through `p`,
and that line had at most the two played cells empty. -/
private theorem row_or_col_le_two {n : ℕ} {S : Finset (Cell n)}
    (hS : placementPenult (ticEnded n) S) {p : Cell n} (hp : p ∉ S) :
    (rowHoles S p.1).card ≤ 2 ∨ (colHoles S p.2).card ≤ 2 := by
  obtain ⟨q, hq, hterminal⟩ := (hS.2 p hp).2
  have hqS : q ∉ S := fun h => hq (Finset.mem_insert_of_mem h)
  have hprev : ¬ placementTerminal (ticEnded n) (insert q S) := (hS.2 q hqS).1
  rcases hterminal with htic | huniv
  · rcases htic with ⟨i, hi⟩ | ⟨j, hj⟩
    · obtain ⟨⟨k, hk⟩, hcard⟩ := holes_on_completed_line (fun k => (i, k)) Prod.snd
        (fun _ => rfl) hi (fun h => hprev (Or.inl (Or.inl ⟨i, h⟩)))
      have hi' : i = p.1 := congrArg Prod.fst hk
      left
      rw [rowHoles_card_eq, ← hi']
      exact hcard
    · obtain ⟨⟨k, hk⟩, hcard⟩ := holes_on_completed_line (fun k => (k, j)) Prod.fst
        (fun _ => rfl) hj (fun h => hprev (Or.inl (Or.inr ⟨j, h⟩)))
      have hj' : j = p.2 := congrArg Prod.snd hk
      right
      rw [colHoles_card_eq, ← hj']
      exact hcard
  · -- The two moves fill the board, so the row through `p` has at most two holes.
    left
    rw [rowHoles_card_eq]
    have hsub : Finset.univ.filter (fun c => (p.1, c) ∉ S) ⊆ {p.2, q.2} := by
      intro c hc
      have hmem : (p.1, c) ∈ insert q (insert p S) := huniv ▸ Finset.mem_univ _
      simp only [Finset.mem_insert] at hmem
      rcases hmem with h1 | h1 | hmemS
      · have h2 : c = q.2 := congrArg Prod.snd h1
        rw [h2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · have h2 : c = p.2 := congrArg Prod.snd h1
        rw [h2]; exact Finset.mem_insert_self _ _
      · exact ((Finset.mem_filter.mp hc).2 hmemS).elim
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- Every row of a penult has a hole, since no row is full. -/
private theorem exists_row_hole {n : ℕ} {S : Finset (Cell n)}
    (hS : placementPenult (ticEnded n) S) (r : Fin n) : ∃ c, (r, c) ∉ S := by
  by_contra! hf
  exact hS.1 (Or.inl (Or.inl ⟨r, hf⟩))

/-- Every column of a penult has a hole, since no column is full. -/
private theorem exists_col_hole {n : ℕ} {S : Finset (Cell n)}
    (hS : placementPenult (ticEnded n) S) (c : Fin n) : ∃ r, (r, c) ∉ S := by
  by_contra! hf
  exact hS.1 (Or.inl (Or.inr ⟨c, hf⟩))

/-- Every row of a penult has at least two holes: with exactly one hole,
playing it would complete the row, so the resulting position would be
terminal rather than an ult. -/
private theorem two_le_rowHoles {n : ℕ} {S : Finset (Cell n)}
    (hS : placementPenult (ticEnded n) S) (r : Fin n) : 2 ≤ (rowHoles S r).card := by
  rw [rowHoles_card_eq]
  obtain ⟨c₀, hc₀⟩ := exists_row_hole hS r
  by_contra hlt
  have hle : (Finset.univ.filter fun c => (r, c) ∉ S).card ≤ 1 := by omega
  have hsub : Finset.univ.filter (fun c => (r, c) ∉ S) ⊆ {c₀} := by
    intro c hc
    simp only [Finset.mem_singleton]
    by_contra hne
    have hc₀mem : c₀ ∈ Finset.univ.filter (fun c => (r, c) ∉ S) := by
      simp [hc₀]
    have h2 := Finset.one_lt_card.mpr ⟨c₀, hc₀mem, c, hc, fun h => hne h.symm⟩
    omega
  have hfull : ∀ c, (r, c) ∈ insert (r, c₀) S := by
    intro c
    by_cases hc : (r, c) ∈ S
    · exact Finset.mem_insert_of_mem hc
    · have : c = c₀ := by
        have := hsub (by simp [hc] : c ∈ Finset.univ.filter (fun c => (r, c) ∉ S))
        exact Finset.mem_singleton.mp this
      subst this
      exact Finset.mem_insert_self _ _
  exact (hS.2 (r, c₀) hc₀).1 (Or.inl (Or.inl ⟨r, hfull⟩))

/-- Every column of a penult has at least two holes, by the symmetric argument. -/
private theorem two_le_colHoles {n : ℕ} {S : Finset (Cell n)}
    (hS : placementPenult (ticEnded n) S) (c : Fin n) : 2 ≤ (colHoles S c).card := by
  rw [colHoles_card_eq]
  obtain ⟨r₀, hr₀⟩ := exists_col_hole hS c
  by_contra hlt
  have hle : (Finset.univ.filter fun r => (r, c) ∉ S).card ≤ 1 := by omega
  have hsub : Finset.univ.filter (fun r => (r, c) ∉ S) ⊆ {r₀} := by
    intro r hr
    simp only [Finset.mem_singleton]
    by_contra hne
    have hr₀mem : r₀ ∈ Finset.univ.filter (fun r => (r, c) ∉ S) := by
      simp [hr₀]
    have h2 := Finset.one_lt_card.mpr ⟨r₀, hr₀mem, r, hr, fun h => hne h.symm⟩
    omega
  have hfull : ∀ r, (r, c) ∈ insert (r₀, c) S := by
    intro r
    by_cases hr : (r, c) ∈ S
    · exact Finset.mem_insert_of_mem hr
    · have : r = r₀ := by
        have := hsub (by simp [hr] : r ∈ Finset.univ.filter (fun r => (r, c) ∉ S))
        exact Finset.mem_singleton.mp this
      subst this
      exact Finset.mem_insert_self _ _
  exact (hS.2 (r₀, c) hr₀).1 (Or.inl (Or.inr ⟨c, hfull⟩))

private theorem card_filter_fst_eq_sum {n : ℕ} (T : Finset (Cell n))
    (P : Fin n → Prop) [DecidablePred P] :
    (T.filter fun p => P p.1).card =
      ∑ r ∈ Finset.univ.filter P, (T.filter fun p => p.1 = r).card := by
  have hfib := Finset.card_eq_sum_card_fiberwise (s := T.filter fun p => P p.1)
    (f := Prod.fst) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [hfib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro r _
  by_cases hP : P r
  · simp only [hP, ite_true]
    have heq : (T.filter fun p => P p.1).filter (fun p => p.1 = r) =
        T.filter fun p => p.1 = r := by
      rw [Finset.filter_filter]
      apply Finset.filter_congr
      intro a _
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨h ▸ hP, h⟩
    rw [heq]
  · simp only [hP, ite_false]
    have heq : (T.filter fun p => P p.1).filter (fun p => p.1 = r) = ∅ := by
      rw [Finset.filter_filter]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      have ha' := Finset.mem_filter.mp ha
      exact hP (ha'.2.2 ▸ ha'.2.1)
    rw [heq, Finset.card_empty]

private theorem card_filter_snd_eq_sum {n : ℕ} (T : Finset (Cell n))
    (P : Fin n → Prop) [DecidablePred P] :
    (T.filter fun p => P p.2).card =
      ∑ c ∈ Finset.univ.filter P, (T.filter fun p => p.2 = c).card := by
  have hfib := Finset.card_eq_sum_card_fiberwise (s := T.filter fun p => P p.2)
    (f := Prod.snd) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [hfib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hP : P c
  · simp only [hP, ite_true]
    have heq : (T.filter fun p => P p.2).filter (fun p => p.2 = c) =
        T.filter fun p => p.2 = c := by
      rw [Finset.filter_filter]
      apply Finset.filter_congr
      intro a _
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨h ▸ hP, h⟩
    rw [heq]
  · simp only [hP, ite_false]
    have heq : (T.filter fun p => P p.2).filter (fun p => p.2 = c) = ∅ := by
      rw [Finset.filter_filter]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      have ha' := Finset.mem_filter.mp ha
      exact hP (ha'.2.2 ▸ ha'.2.1)
    rw [heq, Finset.card_empty]

private theorem sum_rowHoles {n : ℕ} (S : Finset (Cell n)) :
    ∑ r, (rowHoles S r).card = (Finset.univ \ S).card := by
  calc
    ∑ r, (rowHoles S r).card
      = ∑ r, ((Finset.univ \ S).filter fun p => p.1 = r).card :=
        Finset.sum_congr rfl fun r _ => rfl
  _ = (Finset.univ \ S).card := (Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ \ S) (f := Prod.fst) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm

private theorem sum_colHoles {n : ℕ} (S : Finset (Cell n)) :
    ∑ c, (colHoles S c).card = (Finset.univ \ S).card := by
  calc
    ∑ c, (colHoles S c).card
      = ∑ c, ((Finset.univ \ S).filter fun p => p.2 = c).card :=
        Finset.sum_congr rfl fun c _ => rfl
  _ = (Finset.univ \ S).card := (Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ \ S) (f := Prod.snd) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm

/-- A row with at least three holes has all its holes in columns with at most
two holes, and hence at most as many holes as there are such columns. -/
private theorem rowHoles_card_le_goodCols {n : ℕ} {S : Finset (Cell n)}
    (hS : placementPenult (ticEnded n) S) {r : Fin n}
    (hr : ¬ (rowHoles S r).card ≤ 2) :
    (rowHoles S r).card ≤
      (Finset.univ.filter fun c => (colHoles S c).card ≤ 2).card := by
  rw [rowHoles_card_eq]
  apply Finset.card_le_card
  intro c hc
  have hcS : (r, c) ∉ S := (Finset.mem_filter.mp hc).2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases row_or_col_le_two hS hcS with h | h
  · exact absurd h hr
  · exact h

/-- A column with at least three holes has all its holes in rows with at most
two holes, and hence at most as many holes as there are such rows. -/
private theorem colHoles_card_le_goodRows {n : ℕ} {S : Finset (Cell n)}
    (hS : placementPenult (ticEnded n) S) {c : Fin n}
    (hc : ¬ (colHoles S c).card ≤ 2) :
    (colHoles S c).card ≤
      (Finset.univ.filter fun r => (rowHoles S r).card ≤ 2).card := by
  rw [colHoles_card_eq]
  apply Finset.card_le_card
  intro r hr
  have hrS : (r, c) ∉ S := (Finset.mem_filter.mp hr).2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases row_or_col_le_two hS hrS with h | h
  · exact h
  · exact absurd h hc

/-- The holes in rows with at least three holes are at most twice the number
of columns with at most two holes: every such hole lies in a column with at
most two holes, and each such column has exactly two holes. -/
private theorem sum_badRows_le {n : ℕ} {S : Finset (Cell n)}
    (hS : placementPenult (ticEnded n) S) :
    ∑ r ∈ Finset.univ.filter (fun r => ¬ (rowHoles S r).card ≤ 2), (rowHoles S r).card ≤
      2 * (Finset.univ.filter fun c => (colHoles S c).card ≤ 2).card := by
  have hsub : (Finset.univ \ S).filter (fun p => ¬ (rowHoles S p.1).card ≤ 2) ⊆
      (Finset.univ \ S).filter (fun p => (colHoles S p.2).card ≤ 2) := by
    intro p hp
    have hpS : p ∉ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).2
    have hp1 : ¬ (rowHoles S p.1).card ≤ 2 := (Finset.mem_filter.mp hp).2
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    refine ⟨hpS, ?_⟩
    rcases row_or_col_le_two hS hpS with h | h
    · exact absurd h hp1
    · exact h
  have hA := card_filter_fst_eq_sum (Finset.univ \ S)
    (fun r => ¬ (rowHoles S r).card ≤ 2)
  have hB := card_filter_snd_eq_sum (Finset.univ \ S)
    (fun c => (colHoles S c).card ≤ 2)
  have hB2 : ∑ c ∈ Finset.univ.filter (fun c => (colHoles S c).card ≤ 2),
      (colHoles S c).card =
      2 * (Finset.univ.filter fun c => (colHoles S c).card ≤ 2).card := by
    have hsum : ∑ c ∈ Finset.univ.filter (fun c => (colHoles S c).card ≤ 2),
        (colHoles S c).card =
        ∑ _c ∈ Finset.univ.filter (fun c => (colHoles S c).card ≤ 2), 2 := by
      apply Finset.sum_congr rfl
      intro c hc
      have hc2 : (colHoles S c).card ≤ 2 := (Finset.mem_filter.mp hc).2
      exact le_antisymm hc2 (two_le_colHoles hS c)
    rw [hsum, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
  calc
    ∑ r ∈ Finset.univ.filter (fun r => ¬ (rowHoles S r).card ≤ 2), (rowHoles S r).card
      = ((Finset.univ \ S).filter fun p => ¬ (rowHoles S p.1).card ≤ 2).card := hA.symm
  _ ≤ ((Finset.univ \ S).filter fun p => (colHoles S p.2).card ≤ 2).card :=
      Finset.card_le_card hsub
  _ = ∑ c ∈ Finset.univ.filter (fun c => (colHoles S c).card ≤ 2),
        (colHoles S c).card := hB
  _ = 2 * (Finset.univ.filter fun c => (colHoles S c).card ≤ 2).card := hB2

/-- The symmetric bound for the holes in columns with at least three holes. -/
private theorem sum_badCols_le {n : ℕ} {S : Finset (Cell n)}
    (hS : placementPenult (ticEnded n) S) :
    ∑ c ∈ Finset.univ.filter (fun c => ¬ (colHoles S c).card ≤ 2), (colHoles S c).card ≤
      2 * (Finset.univ.filter fun r => (rowHoles S r).card ≤ 2).card := by
  have hsub : (Finset.univ \ S).filter (fun p => ¬ (colHoles S p.2).card ≤ 2) ⊆
      (Finset.univ \ S).filter (fun p => (rowHoles S p.1).card ≤ 2) := by
    intro p hp
    have hpS : p ∉ S := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp).1).2
    have hp2 : ¬ (colHoles S p.2).card ≤ 2 := (Finset.mem_filter.mp hp).2
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
    refine ⟨hpS, ?_⟩
    rcases row_or_col_le_two hS hpS with h | h
    · exact h
    · exact absurd h hp2
  have hA := card_filter_snd_eq_sum (Finset.univ \ S)
    (fun c => ¬ (colHoles S c).card ≤ 2)
  have hB := card_filter_fst_eq_sum (Finset.univ \ S)
    (fun r => (rowHoles S r).card ≤ 2)
  have hB2 : ∑ r ∈ Finset.univ.filter (fun r => (rowHoles S r).card ≤ 2),
      (rowHoles S r).card =
      2 * (Finset.univ.filter fun r => (rowHoles S r).card ≤ 2).card := by
    have hsum : ∑ r ∈ Finset.univ.filter (fun r => (rowHoles S r).card ≤ 2),
        (rowHoles S r).card =
        ∑ _r ∈ Finset.univ.filter (fun r => (rowHoles S r).card ≤ 2), 2 := by
      apply Finset.sum_congr rfl
      intro r hr
      have hr2 : (rowHoles S r).card ≤ 2 := (Finset.mem_filter.mp hr).2
      exact le_antisymm hr2 (two_le_rowHoles hS r)
    rw [hsum, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
  calc
    ∑ c ∈ Finset.univ.filter (fun c => ¬ (colHoles S c).card ≤ 2), (colHoles S c).card
      = ((Finset.univ \ S).filter fun p => ¬ (colHoles S p.2).card ≤ 2).card := hA.symm
  _ ≤ ((Finset.univ \ S).filter fun p => (rowHoles S p.1).card ≤ 2).card :=
      Finset.card_le_card hsub
  _ = ∑ r ∈ Finset.univ.filter (fun r => (rowHoles S r).card ≤ 2),
        (rowHoles S r).card := hB
  _ = 2 * (Finset.univ.filter fun r => (rowHoles S r).card ≤ 2).card := hB2

end MetaMathlibExt.impartialTic_dual_penult_card_le

namespace MetaMathlibExt

open impartialTic_dual_penult_card_le

/-- **Token bound for dual Impartial Tic penults.** Let $n \ge 5$. If $S$ is a penult of
Impartial Tic on the $n \times n$ board, then at most $4(n - 2)$ cells of the board lie outside
$S$.

In the dual of Impartial Tic, tokens are removed from a full board and play ends once some row or
column is empty; its penults are the sets of empty cells of Impartial Tic penults, so this says
that a penult of the dual game on the $n \times n$ board has at most $4(n - 2)$ tokens.

Source: Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek Thanatipanonda, *The
Penults of Tak: Adventures in Impartial, Normal-Play, Positional Games*, INTEGERS 25 (2025),
Article G1, Proposition 4 (`integers-2025-G1-prop-4`). -/
public theorem impartialTic_dual_penult_card_le {n : ℕ} (hn : 5 ≤ n)
    {S : Finset (Fin n × Fin n)} (hS : placementPenult (ticEnded n) S) :
    (Finset.univ \ S).card ≤ 4 * (n - 2) := by
  have hmR : (Finset.univ \ S).card =
      ∑ r ∈ Finset.univ.filter (fun r => (rowHoles S r).card ≤ 2), (rowHoles S r).card +
      ∑ r ∈ Finset.univ.filter (fun r => ¬ (rowHoles S r).card ≤ 2), (rowHoles S r).card := by
    rw [← sum_rowHoles S]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hmC : (Finset.univ \ S).card =
      ∑ c ∈ Finset.univ.filter (fun c => (colHoles S c).card ≤ 2), (colHoles S c).card +
      ∑ c ∈ Finset.univ.filter (fun c => ¬ (colHoles S c).card ≤ 2), (colHoles S c).card := by
    rw [← sum_colHoles S]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hgoodR : ∑ r ∈ Finset.univ.filter (fun r => (rowHoles S r).card ≤ 2),
      (rowHoles S r).card =
      2 * (Finset.univ.filter fun r => (rowHoles S r).card ≤ 2).card := by
    have hsum : ∑ r ∈ Finset.univ.filter (fun r => (rowHoles S r).card ≤ 2),
        (rowHoles S r).card =
        ∑ _r ∈ Finset.univ.filter (fun r => (rowHoles S r).card ≤ 2), 2 := by
      apply Finset.sum_congr rfl
      intro r hr
      have hr2 : (rowHoles S r).card ≤ 2 := (Finset.mem_filter.mp hr).2
      exact le_antisymm hr2 (two_le_rowHoles hS r)
    rw [hsum, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
  have hgoodC : ∑ c ∈ Finset.univ.filter (fun c => (colHoles S c).card ≤ 2),
      (colHoles S c).card =
      2 * (Finset.univ.filter fun c => (colHoles S c).card ≤ 2).card := by
    have hsum : ∑ c ∈ Finset.univ.filter (fun c => (colHoles S c).card ≤ 2),
        (colHoles S c).card =
        ∑ _c ∈ Finset.univ.filter (fun c => (colHoles S c).card ≤ 2), 2 := by
      apply Finset.sum_congr rfl
      intro c hc
      have hc2 : (colHoles S c).card ≤ 2 := (Finset.mem_filter.mp hc).2
      exact le_antisymm hc2 (two_le_colHoles hS c)
    rw [hsum, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
  have hcardR : (Finset.univ.filter fun r => ¬ (rowHoles S r).card ≤ 2).card +
      (Finset.univ.filter fun r => (rowHoles S r).card ≤ 2).card = n := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun r => (rowHoles S r).card ≤ 2)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    omega
  have hcardC : (Finset.univ.filter fun c => ¬ (colHoles S c).card ≤ 2).card +
      (Finset.univ.filter fun c => (colHoles S c).card ≤ 2).card = n := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun c => (colHoles S c).card ≤ 2)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    omega
  have hbadR := sum_badRows_le hS
  by_cases hcase : (Finset.univ.filter fun r => (rowHoles S r).card ≤ 2).card +
      (Finset.univ.filter fun c => (colHoles S c).card ≤ 2).card ≤ 2 * (n - 2)
  · calc
      (Finset.univ \ S).card
        = ∑ r ∈ Finset.univ.filter (fun r => (rowHoles S r).card ≤ 2), (rowHoles S r).card +
          ∑ r ∈ Finset.univ.filter (fun r => ¬ (rowHoles S r).card ≤ 2),
            (rowHoles S r).card := hmR
    _ ≤ 2 * (Finset.univ.filter fun r => (rowHoles S r).card ≤ 2).card +
          2 * (Finset.univ.filter fun c => (colHoles S c).card ≤ 2).card := by
        rw [hgoodR]
        exact Nat.add_le_add_left hbadR _
    _ ≤ 4 * (n - 2) := by omega
  · have hsmall : (Finset.univ.filter fun r => ¬ (rowHoles S r).card ≤ 2).card +
        (Finset.univ.filter fun c => ¬ (colHoles S c).card ≤ 2).card ≤ 3 := by omega
    have hperR : ∑ r ∈ Finset.univ.filter (fun r => ¬ (rowHoles S r).card ≤ 2),
        (rowHoles S r).card ≤
        (Finset.univ.filter fun r => ¬ (rowHoles S r).card ≤ 2).card *
          (Finset.univ.filter fun c => (colHoles S c).card ≤ 2).card := by
      have hle := Finset.sum_le_sum (s := Finset.univ.filter
        (fun r => ¬ (rowHoles S r).card ≤ 2)) (f := fun r => (rowHoles S r).card)
        (g := fun _ => (Finset.univ.filter fun c => (colHoles S c).card ≤ 2).card)
        (fun r hr => rowHoles_card_le_goodCols hS (Finset.mem_filter.mp hr).2)
      rwa [Finset.sum_const, nsmul_eq_mul] at hle
    have hperC : ∑ c ∈ Finset.univ.filter (fun c => ¬ (colHoles S c).card ≤ 2),
        (colHoles S c).card ≤
        (Finset.univ.filter fun c => ¬ (colHoles S c).card ≤ 2).card *
          (Finset.univ.filter fun r => (rowHoles S r).card ≤ 2).card := by
      have hle := Finset.sum_le_sum (s := Finset.univ.filter
        (fun c => ¬ (colHoles S c).card ≤ 2)) (f := fun c => (colHoles S c).card)
        (g := fun _ => (Finset.univ.filter fun r => (rowHoles S r).card ≤ 2).card)
        (fun c hc => colHoles_card_le_goodRows hS (Finset.mem_filter.mp hc).2)
      rwa [Finset.sum_const, nsmul_eq_mul] at hle
    have hUrow : (Finset.univ \ S).card ≤
        2 * (Finset.univ.filter fun r => (rowHoles S r).card ≤ 2).card +
        (Finset.univ.filter fun r => ¬ (rowHoles S r).card ≤ 2).card *
          (Finset.univ.filter fun c => (colHoles S c).card ≤ 2).card := by
      rw [hmR, hgoodR]
      exact Nat.add_le_add_left hperR _
    have hUcol : (Finset.univ \ S).card ≤
        2 * (Finset.univ.filter fun c => (colHoles S c).card ≤ 2).card +
        (Finset.univ.filter fun c => ¬ (colHoles S c).card ≤ 2).card *
          (Finset.univ.filter fun r => (rowHoles S r).card ≤ 2).card := by
      rw [hmC, hgoodC]
      exact Nat.add_le_add_left hperC _
    have hcasesR : (Finset.univ.filter fun r => ¬ (rowHoles S r).card ≤ 2).card = 0 ∨
        (Finset.univ.filter fun r => ¬ (rowHoles S r).card ≤ 2).card = 1 ∨
        (Finset.univ.filter fun r => ¬ (rowHoles S r).card ≤ 2).card = 2 ∨
        (Finset.univ.filter fun r => ¬ (rowHoles S r).card ≤ 2).card = 3 := by omega
    have hcasesC : (Finset.univ.filter fun c => ¬ (colHoles S c).card ≤ 2).card = 0 ∨
        (Finset.univ.filter fun c => ¬ (colHoles S c).card ≤ 2).card = 1 ∨
        (Finset.univ.filter fun c => ¬ (colHoles S c).card ≤ 2).card = 2 ∨
        (Finset.univ.filter fun c => ¬ (colHoles S c).card ≤ 2).card = 3 := by omega
    rcases hcasesR with hk | hk | hk | hk <;>
      rcases hcasesC with hl | hl | hl | hl <;>
      rw [hk] at hUrow <;> rw [hl] at hUcol <;> omega


-- Filling at most one hole cannot complete a line with at least two holes.
private theorem not_terminal_of_two_holes {n : ℕ} (hn : 0 < n)
    {S : Finset (Fin n × Fin n)} (p : Fin n × Fin n)
    (hr : ∀ i, 2 ≤ (rowHoles S i).card) (hc : ∀ j, 2 ≤ (colHoles S j).card) :
    ¬ placementTerminal (ticEnded n) (insert p S) := by
  have hnot {H : Finset (Fin n × Fin n)} (hH : 2 ≤ H.card)
      (hmem : ∀ q ∈ H, q ∉ S) : ¬ ∀ q ∈ H, q ∈ insert p S := by
    intro h
    have hsub : H ⊆ {p} := fun q hq => by
      simpa [Finset.mem_insert, hmem q hq] using h q hq
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    omega
  have hrow (i : Fin n) : ¬ ∀ j, (i, j) ∈ insert p S := by
    refine fun h => hnot (hr i) (fun q hq => ?_) fun q hq => ?_
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).2
    · rcases q with ⟨a, b⟩
      have ha : a = i := (Finset.mem_filter.mp hq).2
      exact ha.symm ▸ h b
  have hcol (j : Fin n) : ¬ ∀ i, (i, j) ∈ insert p S := by
    refine fun h => hnot (hc j) (fun q hq => ?_) fun q hq => ?_
    · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hq).1).2
    · rcases q with ⟨a, b⟩
      have hb : b = j := (Finset.mem_filter.mp hq).2
      exact hb.symm ▸ h a
  rintro ((⟨i, hi⟩ | ⟨j, hj⟩) | hu)
  · exact hrow i hi
  · exact hcol j hj
  · exact hrow ⟨0, hn⟩ fun j => hu ▸ Finset.mem_univ _

-- If there are precisely two holes on a line, the other hole completes it.
private theorem completes_line {α β : Type*} [DecidableEq α] [Fintype β]
    {S : Finset α} {p : α} {line : β → α} (hinj : Function.Injective line)
    (hp : p ∉ S) (hpLine : p ∈ Set.range line)
    (h : (Finset.univ.filter fun i => line i ∉ S).card = 2) :
    ∃ q ∉ insert p S, ∀ i, line i ∈ insert q (insert p S) := by
  classical
  obtain ⟨k, rfl⟩ := hpLine
  obtain ⟨i, j, hij, hline⟩ := Finset.card_eq_two.mp h
  have hk : k ∈ ({i, j} : Finset β) := hline ▸ (by simp [hp] :
    k ∈ Finset.univ.filter fun i => line i ∉ S)
  have reply {u v : β} (huv : u ≠ v) (heq : (Finset.univ.filter fun i => line i ∉ S) = {u, v})
      (hku : k = u) : ∃ q ∉ insert (line k) S,
        ∀ i, line i ∈ insert q (insert (line k) S) := by
    subst u
    have hvm : v ∈ (Finset.univ.filter fun i => line i ∉ S) := by simp [heq]
    have hv := (Finset.mem_filter.mp hvm).2
    refine ⟨line v, by simp [Finset.mem_insert, hinj.ne huv.symm, hv], fun t => ?_⟩
    by_cases ht : line t ∈ S
    · simp [ht]
    · have hm : t ∈ ({k, v} : Finset β) := heq ▸ (by simp [ht] :
        t ∈ Finset.univ.filter fun i => line i ∉ S)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl <;> simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with hi | hj
  · exact reply hij hline hi
  · exact reply hij.symm (hline.trans (Finset.pair_comm _ _)) hj

/-- **Hole criterion for an Impartial Tic penult.** On a nonempty square board, an occupied
set `S` is a penult if and only if every row and every column has at least two empty cells and
each empty cell lies in a row or a column with exactly two empty cells. -/
public theorem impartialTic_penult_iff_hole_counts {n : ℕ} (hn : 0 < n)
    (S : Finset (Fin n × Fin n)) : placementPenult (ticEnded n) S ↔
      (∀ i, 2 ≤ (Finset.univ.filter fun j => (i, j) ∉ S).card) ∧
      (∀ j, 2 ≤ (Finset.univ.filter fun i => (i, j) ∉ S).card) ∧
      ∀ p ∉ S, (Finset.univ.filter fun j => (p.1, j) ∉ S).card = 2 ∨
        (Finset.univ.filter fun i => (i, p.2) ∉ S).card = 2 := by
  simp_rw [← rowHoles_card_eq, ← colHoles_card_eq]
  constructor
  · intro h
    refine ⟨two_le_rowHoles h, two_le_colHoles h, fun p hp => ?_⟩
    exact (row_or_col_le_two h hp).imp (fun he => le_antisymm he (two_le_rowHoles h _))
      (fun he => le_antisymm he (two_le_colHoles h _))
  · rintro ⟨hr, hc, hs⟩
    refine ⟨fun ht => not_terminal_of_two_holes hn (⟨0, hn⟩, ⟨0, hn⟩) hr hc ?_,
      fun p hp => ⟨not_terminal_of_two_holes hn p hr hc, ?_⟩⟩
    · rcases ht with ((⟨i, hi⟩ | ⟨j, hj⟩) | hu)
      · exact Or.inl (Or.inl ⟨i, fun j => Finset.mem_insert_of_mem (hi j)⟩)
      · exact Or.inl (Or.inr ⟨j, fun i => Finset.mem_insert_of_mem (hj i)⟩)
      · exact Or.inr (by simp [hu])
    · rcases hs p hp with he | he
      · rw [rowHoles_card_eq] at he
        obtain ⟨q, hq, h⟩ := completes_line (line := fun j => (p.1, j))
          (fun _ _ hij => congrArg Prod.snd hij) hp ⟨p.2, Prod.eta _⟩ he
        exact ⟨q, hq, Or.inl (Or.inl ⟨p.1, h⟩)⟩
      · rw [colHoles_card_eq] at he
        obtain ⟨q, hq, h⟩ := completes_line (line := fun i => (i, p.2))
          (fun _ _ hij => congrArg Prod.fst hij) hp ⟨p.1, Prod.eta _⟩ he
        exact ⟨q, hq, Or.inl (Or.inr ⟨p.2, h⟩)⟩


open scoped BigOperators

namespace DualTicConstructions

private def rowDegree {R C : Type*} [Fintype C] (P : R → C → Bool) (i : R) : ℕ :=
  (Finset.univ.filter fun j => P i j).card

private def colDegree {R C : Type*} [Fintype R] (P : R → C → Bool) (j : C) : ℕ :=
  (Finset.univ.filter fun i => P i j).card

private def Good {R C : Type*} [Fintype R] [Fintype C] (P : R → C → Bool) : Prop :=
  (∀ i, 2 ≤ rowDegree P i) ∧ (∀ j, 2 ≤ colDegree P j) ∧
    ∀ i j, P i j → rowDegree P i = 2 ∨ colDegree P j = 2

private def mass {R C : Type*} [Fintype R] [Fintype C] (P : R → C → Bool) : ℕ :=
  ∑ i, rowDegree P i

private theorem good_occupancy {n : ℕ} (hn : 0 < n) (P : Fin n → Fin n → Bool) (h : Good P) :
    ∃ S : Finset (Fin n × Fin n), placementPenult (ticEnded n) S ∧
      (Finset.univ \ S).card = mass P := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p => !P p.1 p.2
  have hS (p : Fin n × Fin n) : p ∉ S ↔ P p.1 p.2 := by simp [S]
  have hr (i : Fin n) : (Finset.univ.filter fun j => (i, j) ∉ S).card = rowDegree P i := by
    congr 1
    ext j
    simp [hS]
  have hc (j : Fin n) : (Finset.univ.filter fun i => (i, j) ∉ S).card = colDegree P j := by
    congr 1
    ext i
    simp [hS]
  refine ⟨S, (impartialTic_penult_iff_hole_counts hn S).2 ?_, ?_⟩
  · simp only [hr, hc]
    exact ⟨h.1, h.2.1, fun p hp => h.2.2 p.1 p.2 ((hS p).1 hp)⟩
  · rw [← sum_rowHoles S]
    simp only [rowHoles_card_eq, hr, mass]

private theorem card_filter_relabel {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (f : β → Bool) :
    (Finset.univ.filter fun i => f (e i)).card = (Finset.univ.filter fun j => f j).card := by
  simpa only [Fintype.card_subtype] using
    Fintype.card_congr (Equiv.subtypeEquiv e (fun _ => Iff.rfl) :
      {i // f (e i)} ≃ {j // f j})

private theorem good_relabel {R C R' C' : Type*} [Fintype R] [Fintype C] [Fintype R'] [Fintype C']
    (e : R' ≃ R) (f : C' ≃ C) {P : R → C → Bool} (h : Good P) :
    Good (fun i j => P (e i) (f j)) ∧ mass (fun i j => P (e i) (f j)) = mass P := by
  have hr (i : R') : rowDegree (fun i j => P (e i) (f j)) i = rowDegree P (e i) :=
    card_filter_relabel f _
  have hc (j : C') : colDegree (fun i j => P (e i) (f j)) j = colDegree P (f j) :=
    card_filter_relabel e (fun i => P i (f j))
  refine ⟨⟨fun i => (hr i).symm ▸ h.1 (e i), fun j => (hc j).symm ▸ h.2.1 (f j),
    fun i j hij => ?_⟩, ?_⟩
  · rw [hr, hc]
    exact h.2.2 _ _ hij
  · simp only [mass, hr]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private theorem card_filter_sum {α β : Type*} [Fintype α] [Fintype β]
    (f : α ⊕ β → Bool) :
    (Finset.univ.filter fun x => f x).card = (Finset.univ.filter fun x => f (.inl x)).card +
      (Finset.univ.filter fun x => f (.inr x)).card := by
  calc
    _ = ∑ x, (if f x then 1 else 0 : ℕ) := (Finset.sum_boole (R := ℕ) _ _).symm
    _ = _ := by rw [Fintype.sum_sum_type]; simp only [Finset.sum_boole, Nat.cast_id]

private def diagonal {R C R' C' : Type*} (P : R → C → Bool) (Q : R' → C' → Bool) :
    R ⊕ R' → C ⊕ C' → Bool
  | .inl i, .inl j => P i j
  | .inr i, .inr j => Q i j
  | _, _ => false

private theorem good_diagonal {R C R' C' : Type*} [Fintype R] [Fintype C] [Fintype R'] [Fintype C']
    {P : R → C → Bool} {Q : R' → C' → Bool} (hP : Good P) (hQ : Good Q) :
    Good (diagonal P Q) ∧ mass (diagonal P Q) = mass P + mass Q := by
  have r₁ (i : R) : rowDegree (diagonal P Q) (.inl i) = rowDegree P i := by
    unfold rowDegree
    rw [card_filter_sum (fun j => diagonal P Q _ j)]
    simp [diagonal]; rfl
  have r₂ (i : R') : rowDegree (diagonal P Q) (.inr i) = rowDegree Q i := by
    unfold rowDegree
    rw [card_filter_sum (fun j => diagonal P Q _ j)]
    simp [diagonal]; rfl
  have c₁ (j : C) : colDegree (diagonal P Q) (.inl j) = colDegree P j := by
    unfold colDegree
    rw [card_filter_sum (fun i => diagonal P Q i _)]
    simp [diagonal]; rfl
  have c₂ (j : C') : colDegree (diagonal P Q) (.inr j) = colDegree Q j := by
    unfold colDegree
    rw [card_filter_sum (fun i => diagonal P Q i _)]
    simp [diagonal]; rfl
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rintro (i | i)
    · simpa only [r₁] using hP.1 i
    · simpa only [r₂] using hQ.1 i
  · rintro (j | j)
    · simpa only [c₁] using hP.2.1 j
    · simpa only [c₂] using hQ.2.1 j
  · rintro (i | i) (j | j) hij
    · simpa only [r₁, c₁] using hP.2.2 i j hij
    · contradiction
    · contradiction
    · simpa only [r₂, c₂] using hQ.2.2 i j hij
  · simp only [mass, Fintype.sum_sum_type, r₁, r₂]

-- Two disjoint strips grow the board around a rectangular core (Figure 6).
private def strips {R C A B : Type*} (P : R → C → Bool) (h : R → Bool) (v : C → Bool) :
    R ⊕ A → C ⊕ B → Bool
  | .inl i, .inl j => P i j
  | .inl i, .inr _ => h i
  | .inr _, .inl j => v j
  | .inr _, .inr _ => false

private theorem good_strips {R C A B : Type*} [Fintype R] [Fintype C] [Fintype A] [Fintype B]
    {P : R → C → Bool} {h : R → Bool} {v : C → Bool}
    (hh : (Finset.univ.filter fun i => h i).card = 2)
    (hv : (Finset.univ.filter fun j => v j).card = 2)
    (ha : 2 ≤ Fintype.card A) (hb : 2 ≤ Fintype.card B)
    (hr : ∀ i, h i = false → 2 ≤ rowDegree P i)
    (hc : ∀ j, v j = false → 2 ≤ colDegree P j)
    (he : ∀ i j, P i j → (h i = false ∧ rowDegree P i = 2) ∨
      (v j = false ∧ colDegree P j = 2)) :
    Good (strips (A := A) (B := B) P h v) ∧
      mass (strips (A := A) (B := B) P h v) = mass P + 2 * Fintype.card A + 2 * Fintype.card B := by
  let Q := strips (A := A) (B := B) P h v
  change Good Q ∧ mass Q = _
  have r₁ (i : R) : rowDegree Q (.inl i) = rowDegree P i +
      (if h i then Fintype.card B else 0) := by
    unfold rowDegree
    rw [card_filter_sum (fun j => Q (.inl i) j)]
    simp only [Q, strips]
    cases h i <;> simp
  have r₂ (i : A) : rowDegree Q (.inr i) = 2 := by
    unfold rowDegree
    rw [card_filter_sum (fun j => Q (.inr i) j)]
    simp [Q, strips, hv]
  have c₁ (j : C) : colDegree Q (.inl j) = colDegree P j +
      (if v j then Fintype.card A else 0) := by
    unfold colDegree
    rw [card_filter_sum (fun i => Q i (.inl j))]
    simp only [Q, strips]
    cases v j <;> simp
  have c₂ (j : B) : colDegree Q (.inr j) = 2 := by
    unfold colDegree
    rw [card_filter_sum (fun i => Q i (.inr j))]
    simp [Q, strips, hh]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rintro (i | i)
    · rw [r₁]
      cases hi : h i
      · simpa [hi] using hr i hi
      · simp; omega
    · rw [r₂]
  · rintro (j | j)
    · rw [c₁]
      cases hj : v j
      · simpa [hj] using hc j hj
      · simp; omega
    · rw [c₂]
  · rintro (i | i) (j | j) hij
    · rw [r₁, c₁]
      rcases he i j hij with ⟨hi, hd⟩ | ⟨hj, hd⟩
      · exact Or.inl (by simp [hi, hd])
      · exact Or.inr (by simp [hj, hd])
    · exact Or.inr (c₂ j)
    · exact Or.inl (r₂ i)
    · contradiction
  · have hsum : ∑ i, (if h i then Fintype.card B else 0) = 2 * Fintype.card B := by
      rw [← Finset.sum_filter, Finset.sum_const, hh, nsmul_eq_mul, Nat.cast_id]
    simp only [mass, Fintype.sum_sum_type, r₁, r₂, Finset.sum_add_distrib, hsum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
    omega

-- A: the graphs of identity and one cyclic step, disjoint when k ≥ 2.
private def boardA (k : ℕ) (i j : Fin k) : Bool := decide (j = i ∨ j = finRotate k i)

private theorem good_A {k : ℕ} (hk : 2 ≤ k) :
    Good (boardA k) ∧ mass (boardA k) = 2 * k := by
  have hne (i : Fin k) : finRotate k i ≠ i := by
    have : NeZero k := ⟨by omega⟩
    rw [finRotate_apply]
    intro he
    have hz : (1 : Fin k) = 0 := add_left_cancel (he.trans (add_zero i).symm)
    have hz' := congrArg Fin.val hz
    simp [Nat.mod_eq_of_lt (by omega : 1 < k)] at hz'
  have hr (i : Fin k) : rowDegree (boardA k) i = 2 := by
    have he : Finset.univ.filter (fun j => boardA k i j) = {i, finRotate k i} := by
      ext j
      simp [boardA]
    unfold rowDegree
    rw [he, Finset.card_pair (hne i).symm]
  have hc (j : Fin k) : colDegree (boardA k) j = 2 := by
    have he : Finset.univ.filter (fun i => boardA k i j) = {j, (finRotate k).symm j} := by
      ext i
      simp only [boardA, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_insert, Finset.mem_singleton]
      exact or_congr eq_comm (eq_comm.trans (finRotate k).eq_symm_apply.symm)
    have hd : j ≠ (finRotate k).symm j := fun h =>
      hne ((finRotate k).symm j) ((finRotate k).apply_symm_apply j |>.trans h)
    unfold colDegree
    rw [he, Finset.card_pair hd]
  exact ⟨⟨fun i => (hr i).ge, fun j => (hc j).ge, fun i _ _ => Or.inl (hr i)⟩,
    by simp [mass, hr, Nat.mul_comm]⟩

-- B: the first row and column, omitting their intersection, plus the remaining diagonal.
private def boardB (k : ℕ) : Unit ⊕ Fin k → Unit ⊕ Fin k → Bool
  | .inl _, .inl _ => false
  | .inr i, .inr j => decide (i = j)
  | _, _ => true

private theorem good_B_aux {k : ℕ} (hk : 2 ≤ k) :
    Good (boardB k) ∧ mass (boardB k) = 3 * k := by
  have hr₀ (i : Unit) : rowDegree (boardB k) (.inl i) = k := by
    unfold rowDegree
    rw [card_filter_sum (boardB k (.inl i))]
    simp [boardB]
  have hr₁ (i : Fin k) : rowDegree (boardB k) (.inr i) = 2 := by
    unfold rowDegree
    rw [card_filter_sum (boardB k (.inr i))]
    have hf : Finset.univ.filter (fun j : Fin k => j = i) = {i} := by ext; simp
    simp [boardB, eq_comm (a := i), hf]
  have hc₀ (j : Unit) : colDegree (boardB k) (.inl j) = k := by
    unfold colDegree
    rw [card_filter_sum (fun i => boardB k i (.inl j))]
    simp [boardB]
  have hc₁ (j : Fin k) : colDegree (boardB k) (.inr j) = 2 := by
    unfold colDegree
    rw [card_filter_sum (fun i => boardB k i (.inr j))]
    have hf : Finset.univ.filter (fun i : Fin k => i = j) = {j} := by ext; simp
    simp [boardB, hf]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rintro (i | i)
    · simpa only [hr₀] using hk
    · rw [hr₁]
  · rintro (j | j)
    · simpa only [hc₀] using hk
    · rw [hc₁]
  · rintro (i | i) (j | j) h
    · contradiction
    · exact Or.inr (hc₁ j)
    · exact Or.inl (hr₁ i)
    · exact Or.inl (hr₁ i)
  · simp only [mass, Fintype.sum_sum_type, hr₀, hr₁, Finset.sum_const, Finset.card_univ,
      Fintype.card_unit, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    omega

private theorem exists_B {k : ℕ} (hk : 3 ≤ k) :
    ∃ P : Fin k → Fin k → Bool, Good P ∧ mass P = 3 * (k - 1) := by
  let e : Fin k ≃ Unit ⊕ Fin (k - 1) :=
    (finCongr (show k = 1 + (k - 1) by omega)).trans
      (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.ofUnique _ _) (Equiv.refl _)))
  have hg := good_B_aux (k := k - 1) (by omega)
  obtain ⟨hp, hm⟩ := good_relabel e e hg.1
  exact ⟨_, hp, hm.trans hg.2⟩

private theorem exists_diagonal {n k : ℕ} (hk : k ≤ n)
    {P : Fin k → Fin k → Bool} {Q : Fin (n - k) → Fin (n - k) → Bool}
    (hP : Good P) (hQ : Good Q) :
    ∃ R : Fin n → Fin n → Bool, Good R ∧ mass R = mass P + mass Q := by
  let e : Fin n ≃ Fin k ⊕ Fin (n - k) :=
    (finCongr (show n = k + (n - k) by omega)).trans finSumFinEquiv.symm
  obtain ⟨hg, hm⟩ := good_diagonal hP hQ
  obtain ⟨hr, hs⟩ := good_relabel e e hg
  exact ⟨_, hr, hs.trans hm⟩

-- The finite core checks are independent of the eventual board size.
private theorem extend_core {n r c : ℕ} (hrn : r + 2 ≤ n) (hcn : c + 2 ≤ n)
    (P : Fin r → Fin c → Bool) (h : Fin r → Bool) (v : Fin c → Bool)
    (hh : (Finset.univ.filter fun i => h i).card = 2)
    (hv : (Finset.univ.filter fun j => v j).card = 2)
    (hr : ∀ i, h i = false → 2 ≤ rowDegree P i)
    (hc : ∀ j, v j = false → 2 ≤ colDegree P j)
    (he : ∀ i j, P i j → (h i = false ∧ rowDegree P i = 2) ∨
      (v j = false ∧ colDegree P j = 2)) :
    ∃ Q : Fin n → Fin n → Bool, Good Q ∧ mass Q = mass P + 2 * (n - r) + 2 * (n - c) := by
  let er : Fin n ≃ Fin r ⊕ Fin (n - r) :=
    (finCongr (show n = r + (n - r) by omega)).trans finSumFinEquiv.symm
  let ec : Fin n ≃ Fin c ⊕ Fin (n - c) :=
    (finCongr (show n = c + (n - c) by omega)).trans finSumFinEquiv.symm
  obtain ⟨hg, hm⟩ := good_strips (A := Fin (n - r)) (B := Fin (n - c)) hh hv
    (by simpa using (show 2 ≤ n - r by omega)) (by simpa using (show 2 ≤ n - c by omega)) hr hc he
  obtain ⟨hq, hq'⟩ := good_relabel er ec hg
  exact ⟨_, hq, hq'.trans (by simpa using hm)⟩

-- C: both strips start immediately after the blank two-by-two corner.
private theorem exists_C {n : ℕ} (hn : 4 ≤ n) :
    ∃ P : Fin n → Fin n → Bool, Good P ∧ mass P = 4 * (n - 2) := by
  let P : Fin 2 → Fin 2 → Bool := fun _ _ => false
  obtain ⟨Q, hQ, hm⟩ := extend_core hn hn P (fun _ => true) (fun _ => true)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hP : mass P = 0 := by decide
  exact ⟨Q, hQ, by omega⟩

private theorem exists_D9 {n : ℕ} (hn : 5 ≤ n) :
    ∃ P : Fin n → Fin n → Bool, Good P ∧ mass P = 4 * n - 9 := by
  let P : Fin 3 → Fin 3 → Bool := fun i j => [(0, 0), (0, 1), (1, 0)].contains (i.val, j.val)
  let h : Fin 3 → Bool := fun i => decide (1 ≤ i.val)
  obtain ⟨Q, hQ, hm⟩ := extend_core hn hn P h h
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hP : mass P = 3 := by decide
  exact ⟨Q, hQ, by omega⟩

private theorem exists_D10 {n : ℕ} (hn : 6 ≤ n) :
    ∃ P : Fin n → Fin n → Bool, Good P ∧ mass P = 4 * n - 10 := by
  let P : Fin 3 → Fin 4 → Bool := fun i j => decide (i.val < 2 ∧ j.val < 2)
  obtain ⟨Q, hQ, hm⟩ := extend_core (by omega : 3 + 2 ≤ n) hn P
    (fun i => decide (1 ≤ i.val)) (fun j => decide (2 ≤ j.val))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hP : mass P = 4 := by decide
  exact ⟨Q, hQ, by omega⟩

private theorem exists_D11 {n : ℕ} (hn : 6 ≤ n) :
    ∃ P : Fin n → Fin n → Bool, Good P ∧ mass P = 4 * n - 11 := by
  let P : Fin 4 → Fin 4 → Bool := fun i j =>
    [(0, 0), (0, 1), (1, 0), (1, 2), (2, 1)].contains (i.val, j.val)
  let h : Fin 4 → Bool := fun i => decide (2 ≤ i.val)
  obtain ⟨Q, hQ, hm⟩ := extend_core hn hn P h h
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hP : mass P = 5 := by decide
  exact ⟨Q, hQ, by omega⟩

private theorem exists_D12 {n : ℕ} (hn : 6 ≤ n) :
    ∃ P : Fin n → Fin n → Bool, Good P ∧ mass P = 4 * n - 12 := by
  let P : Fin 4 → Fin 4 → Bool := fun i j => decide (i.val < 2 ∧ j.val < 2)
  let h : Fin 4 → Bool := fun i => decide (2 ≤ i.val)
  obtain ⟨Q, hQ, hm⟩ := extend_core hn hn P h h
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hP : mass P = 4 := by decide
  exact ⟨Q, hQ, by omega⟩

private theorem exists_D13 {n : ℕ} (hn : 7 ≤ n) :
    ∃ P : Fin n → Fin n → Bool, Good P ∧ mass P = 4 * n - 13 := by
  let P : Fin 5 → Fin 5 → Bool := fun i j =>
    [(0, 0), (0, 1), (1, 0), (1, 1), (2, 2), (2, 3), (3, 2)].contains (i.val, j.val)
  let h : Fin 5 → Bool := fun i => decide (3 ≤ i.val)
  obtain ⟨Q, hQ, hm⟩ := extend_core hn hn P h h
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hP : mass P = 7 := by decide
  exact ⟨Q, hQ, by omega⟩

private theorem exists_board {n x : ℕ} (hn : 5 ≤ n) (hlo : 2 * n ≤ x) (hhi : x ≤ 4 * (n - 2)) :
    ∃ P : Fin n → Fin n → Bool, Good P ∧ mass P = x := by
  by_cases hA : x = 2 * n
  · rw [hA]
    exact ⟨boardA n, good_A (by omega)⟩
  by_cases hC : x = 4 * (n - 2)
  · rw [hC]
    exact exists_C (by omega)
  by_cases h9 : x = 4 * n - 9
  · rw [h9]
    exact exists_D9 hn
  by_cases h10 : x = 4 * n - 10
  · rw [h10]
    exact exists_D10 (by omega)
  by_cases h11 : x = 4 * n - 11
  · rw [h11]
    exact exists_D11 (by omega)
  by_cases h12 : x = 4 * n - 12
  · rw [h12]
    exact exists_D12 (by omega)
  by_cases h13 : x = 4 * n - 13
  · rw [h13]
    exact exists_D13 (by omega)
  have hn7 : 7 ≤ n := by omega
  by_cases hAB : x ≤ 3 * n - 6
  · let k := 3 * n - 3 - x
    have hk : 3 ≤ k ∧ k ≤ n - 3 := by dsimp [k]; omega
    obtain ⟨Q, hQ, hmassQ⟩ := exists_B (k := n - k) (by omega)
    obtain ⟨R, hR, hmassR⟩ := exists_diagonal (by omega : k ≤ n) (good_A (by omega)).1 hQ
    refine ⟨R, hR, ?_⟩
    rw [hmassR, (good_A (k := k) (by omega)).2, hmassQ]
    dsimp [k]
    omega
  · let k := 4 * n - 11 - x
    have hk : 3 ≤ k ∧ k ≤ n - 4 := by dsimp [k]; omega
    obtain ⟨P, hP, hmassP⟩ := exists_B hk.1
    obtain ⟨Q, hQ, hmassQ⟩ := exists_C (n := n - k) (by omega)
    obtain ⟨R, hR, hmassR⟩ := exists_diagonal (by omega : k ≤ n) hP hQ
    refine ⟨R, hR, ?_⟩
    rw [hmassR, hmassP, hmassQ]
    dsimp [k]
    omega

end DualTicConstructions

/-- **Token counts of dual Impartial Tic penults.** Let $n \ge 5$ and let $x$ be a natural number
with $2n \le x \le 4(n - 2)$. Then there is a penult $S$ of Impartial Tic on the $n \times n$
board such that exactly $x$ cells of the board lie outside $S$.

In the dual of Impartial Tic, tokens are removed from a full board and play ends once some row or
column is empty; its penults are the sets of empty cells of Impartial Tic penults, so this gives a
penult of the dual game on the $n \times n$ board with exactly $x$ tokens.

Source: Boris Alexeev, Paul Ellis, Michael Richter, and Thotsaporn Aek Thanatipanonda, *The
Penults of Tak: Adventures in Impartial, Normal-Play, Positional Games*, INTEGERS 25 (2025),
Article G1, Proposition 5 (`integers-2025-G1-prop-5`). -/
public theorem impartialTic_exists_dual_penult_card {n x : ℕ} (hn : 5 ≤ n)
    (hlo : 2 * n ≤ x) (hhi : x ≤ 4 * (n - 2)) :
    ∃ S : Finset (Fin n × Fin n), placementPenult (ticEnded n) S ∧ (Finset.univ \ S).card = x := by
  obtain ⟨P, hg, hm⟩ := DualTicConstructions.exists_board hn hlo hhi
  rw [← hm]
  exact DualTicConstructions.good_occupancy (by omega) P hg

end MetaMathlibExt
