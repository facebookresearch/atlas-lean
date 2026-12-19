/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Cumulative ballots committed before voter losses -/

@[expose] public section
namespace MathlibExt.GameTheory.CumulativeBallotErasure
open Finset

/-- **Surviving support of the weaker of two targets.** For integers $L$ and $x_i$
and a set $E$ of lost ballots, this is the smaller of the two targets' scores from
the ballots outside $E$: $\min\bigl(\sum_{i\notin E} x_i,\ \sum_{i\notin E}(L-x_i)\bigr)$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 13.8, p. 231, considers coordinated
cumulative votes. The two-target score after ballot losses is specified here. -/
def floorScore {I : Type*} [Fintype I] [DecidableEq I] (L : ℤ) (x : I → ℤ) (E : Finset I) :=
  min (∑ i ∈ univ\E, x i) (∑ i ∈ univ\E, (L - x i))

private theorem removeFrom {I : Type*} [Fintype I] [DecidableEq I] (h e : ℕ) (b : ℤ)
    (card : Fintype.card I = 2 * h) (limit : e ≤ 2 * h) (x : I → ℤ)
    (small : (∑ i, x i) ≤ 2 * h * b + h) : ∃ E : Finset I, E.card=e ∧
      (∑ i ∈ univ\E, x i)≤((2 * h:ℤ) - e) * b + max 0 ((h:ℤ) - e) := by
  classical
  let rich := univ.filter fun i => b<x i
  have sz : (univ : Finset I).card=2 * h := card
  by_cases plenty : e≤rich.card
  · obtain ⟨E, sub, ec⟩ := exists_subset_card_eq plenty
    have much := sum_le_sum (s := E) (f := fun _ : I => b + 1) (g := x) (fun i hi => by
      have v := (mem_filter.mp (sub hi)).2; omega)
    rw [sum_const, ec, nsmul_eq_mul] at much
    have total := sum_sdiff (subset_univ E) (f := x)
    refine ⟨E, ec, ?_⟩; have lo := le_max_right 0 ((h:ℤ) - e)
    nlinarith only [small, much, total, lo]
  · obtain ⟨E, sub, _, ec⟩ := exists_subsuperset_card_eq (n := e)
      (subset_univ rich) (by omega) (by rwa [sz])
    have few := sum_le_sum (s := univ\E) (f := x) (g := fun _ => b) (fun i hi => by
      by_contra! gt; exact (mem_sdiff.mp hi).2 (sub (mem_filter.mpr ⟨mem_univ i, gt⟩)))
    have count := card_sdiff_add_card_eq_card (subset_univ E)
    rw [sz, ec] at count; have ce : ((univ\E).card:ℤ) + e=2 * h := by exact_mod_cast count
    rw [sum_const, nsmul_eq_mul] at few
    refine ⟨E, ec, ?_⟩; nlinarith only [few, congrArg (fun z : ℤ => z * b) ce,
      le_max_left 0 ((h:ℤ) - e)]

/-- **One fixed two-target roster is best against every number of ballot losses.**
Let $h, b \ge 0$ be integers, and let $2h$ voters each split $2b+1$ whole tokens between
two targets: voter $i$ gives an integer $x_i \in \{0,\dots,2b+1\}$ to the first target and
the rest to the second. Put $G(e)=(2h-e)b+\max(0,h-e)$. Some such allocation $x$ satisfies,
for every $e \le 2h$: whichever $e$ ballots are lost, each target keeps at least $G(e)$
votes; and for every integer vector $y$, legal or not, with $y_i$ going to the first target
and $2b+1-y_i$ to the second, some $e$ lost ballots leave one target with at most $G(e)$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 13.8, p. 231, asks about coordinated
voting. The simultaneous guarantees against erased ballots are derived here. -/
theorem allLosses (h b : ℕ) : let I := Fin (2 * h); let L : ℤ := 2 * b + 1
    let legal := fun x : I → ℤ => ∀ i, x i ∈ Set.Icc 0 L
    let G := fun e : ℕ => ((2 * h:ℤ) - e) * b + max 0 ((h:ℤ) - e)
    ∃ x : I → ℤ, legal x ∧ ∀ e≤2 * h, (∀ E : Finset I, E.card=e → G e≤floorScore L x E) ∧
      ∀ y : I → ℤ, ∃ E : Finset I, E.card=e ∧ floorScore L y E≤G e := by
  classical
  intro I L legal G; have card : Fintype.card I=2 * h := Fintype.card_fin _
  have sz : (univ : Finset I).card=2 * h := card
  obtain ⟨A, _, ac⟩ := exists_subset_card_eq (s := (univ : Finset I)) (by rw [sz]; omega : h≤_)
  let x := fun i : I => (b:ℤ) + (if i ∈ A then 1 else 0)
  have mass : (∑ i, x i)=(2 * h:ℤ) * b + h := by
    dsimp [x]; rw [sum_add_distrib, sum_const, sz, nsmul_eq_mul]; simp [ac]
  have total (f : I → ℤ) : (∑ i, (L - f i)) + (∑ i, f i)=(2 * h:ℤ) * L := by
    rw [sum_sub_distrib, sum_const, sz, nsmul_eq_mul]; push_cast; ring
  have bounds i : (b:ℤ)≤x i ∧ x i≤b + 1 := by dsimp [x]; split_ifs <;> omega
  refine ⟨x, fun i => by have u := bounds i; dsimp [L]; constructor <;> omega, ?_⟩
  intro e limit; constructor
  · intro E ec; have count := card_sdiff_add_card_eq_card (subset_univ E)
    rw [ec, sz] at count; have ce : ((univ\E).card:ℤ) + e=2 * h := by exact_mod_cast count
    have keep (f : I → ℤ) (box : ∀ i, (b:ℤ)≤f i ∧ f i≤b + 1) (sum : (∑ i, f i)=(2 * h:ℤ) * b + h) :
        G e≤∑ i ∈ univ\E, f i := by
      have v := sum_le_sum (s := univ\E) fun i _ => (box i).1
      have w := sum_le_sum (s := E) fun i _ => (box i).2
      have id := sum_sdiff (subset_univ E) (f := f); rw [sum] at id
      simp only [sum_const, nsmul_eq_mul, ec] at v w
      dsimp [G]; rw [max_def]; split_ifs <;>
        nlinarith only [v, w, id, congrArg (fun z : ℤ => z * b) ce]
    apply le_min (keep x bounds mass); apply keep
    · intro i; have v := bounds i; dsimp [L]; omega
    · have id := total x; dsimp [L] at id; nlinarith only [mass, id]
  · intro y; by_cases small : (∑ i, y i)≤(2 * h:ℤ) * b + h
    · obtain ⟨E, ec, v⟩ := removeFrom h e b card limit y small
      exact ⟨E, ec, (min_le_left ..).trans v⟩
    · have id := total y; dsimp [L] at id
      obtain ⟨E, ec, v⟩ := removeFrom h e b card limit (fun i => L - y i)
        (by nlinarith only [id, small])
      exact ⟨E, ec, (min_le_right ..).trans v⟩

end MathlibExt.GameTheory.CumulativeBallotErasure
