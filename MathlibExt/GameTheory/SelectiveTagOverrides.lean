/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Two-expert hindsight schedules with a budget on exceptional tags -/

@[expose] public section
namespace MathlibExt.GameTheory.SelectiveTagOverrides

open Finset

/-- **Benchmark with exceptional context tags.** Each tag $i$ accumulates integer losses
$a_i,b_i$ for two experts. Use one default expert and let a set $S$ of at most $k$ tags
use the other expert throughout. The score is cumulative loss, not a count of switches
between consecutive rounds. A tag can contain more than one round. The function below
minimizes over the sets for a fixed default, the first expert with losses $a_i$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 18.3.4, p. 317, compares the learner
with a fixed action. This tag-dependent comparator is defined here. -/
def fixed {I : Type*} [Fintype I] [DecidableEq I] (a b : I → ℤ) (k : ℕ) : ℤ :=
  ((univ.powerset.filter (fun S : Finset I => S.card ≤ k))).inf'
    ⟨∅, by simp⟩ (fun S => ∑ i, if i ∈ S then b i else a i)

/-- **Threshold formula for the best tagged exceptions.** Suppose $S$ contains at most $k$
tags and $t≥0$. If the savings $a_i-b_i$ of its members are at least $t$, the other savings
are at most $t$, and either $S$ uses the whole budget or $t=0$, then it achieves the exact
minimum. That minimum equals the default loss minus $kt$ and minus the sum of the positive
parts of $a_i-b_i-t$. Such a threshold and set always exist, including with ties, more budget
than tags, or no positive gains. The best benchmark with a free default takes the lesser of
this value and the value with the two experts exchanged.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 18.3.4, p. 317, uses cumulative action
losses. The tag threshold certificate and its attainment are proved here. -/
theorem threshold {I : Type*} [Fintype I] [DecidableEq I] (a b : I → ℤ) (k : ℕ) :
    let g := fun i => a i - b i; let B := fun t : ℤ => (∑ i, a i) - k * t-∑ i, max 0 (g i - t)
    let cert := fun (S : Finset I) (t : ℤ) => S.card ≤ k ∧ 0 ≤ t ∧
      (∀ i ∈ S, t ≤ g i) ∧ (∀ i ∉ S, g i ≤ t) ∧ (S.card=k ∨ t=0)
    (∀ S t, cert S t → (∑ i, if i ∈ S then b i else a i) = B t ∧ fixed a b k=B t) ∧
      ∃ S t, cert S t := by
  classical
  intro g B cert
  let pool := univ.powerset.filter (fun S : Finset I => S.card ≤ k)
  have mem (S) : S ∈ pool ↔ S.card ≤ k := by simp [pool]
  have ne : pool.Nonempty := ⟨∅, (mem _).2 (by simp)⟩
  have rep (S : Finset I) : (∑ i, if i ∈ S then b i else a i) = (∑ i, a i)-∑ i ∈ S, g i := by
    have E : (∑ i ∈ S, g i) = ∑ i, if i ∈ S then g i else 0 := by rw [← sum_filter]; simp
    rw [E,← sum_sub_distrib]; apply sum_congr rfl; intro i _; dsimp only [g]; split_ifs <;> ring
  have sz (S : Finset I) (t : ℤ) : (∑ i ∈ S, g i) = S.card * t+∑ i ∈ S, (g i - t) := by
    rw [sum_sub_distrib (f := g) (g := fun _ => t), sum_const, nsmul_eq_mul]; ring
  constructor
  · intro S t h; obtain ⟨cap, pos, above, below, sat⟩ := h
    have exactSum : (∑ i ∈ S, (g i - t)) = ∑ i, max 0 (g i - t) := by
      calc
        _ = ∑ i ∈ S, max 0 (g i - t) :=
          sum_congr rfl fun i hi => (max_eq_right (by linarith [above i hi])).symm
        _ = _ := sum_subset (subset_univ _) fun i _ no => max_eq_left (by linarith [below i no])
    have mult : (S.card:ℤ) * t=k * t := by rcases sat with eq|rfl <;> simp [*]
    have hit : (∑ i, if i ∈ S then b i else a i) = B t := by
      rw [rep, sz S t, exactSum, mult]; dsimp [B]; ring
    refine ⟨hit, le_antisymm ((inf'_le _ (mem _ |>.2 cap)).trans hit.le) ?_⟩
    apply le_inf'; intro Q hq; rw [rep, sz Q t]; dsimp [B]
    have cut := sum_le_sum (s := Q) fun i _ => le_max_right 0 (g i - t)
    have rest := sum_le_sum_of_subset_of_nonneg (f := fun i => max 0 (g i - t)) (subset_univ Q)
      (fun _ _ _ => le_max_left ..)
    have lim : (Q.card:ℤ) ≤ k := by exact_mod_cast (mem Q).1 hq
    linarith [mul_le_mul_of_nonneg_right lim pos]
  · obtain ⟨S, hS, top⟩ := exists_max_image pool (fun S => ∑ i ∈ S, g i) ne
    have cap := (mem S).1 hS
    have ins (i) (hi : i ∉ S) (spare : S.card < k) : g i ≤ 0 := by
      have ok := top (insert i S) ((mem _).2 (by rw [card_insert_of_notMem hi]; omega))
      rw [sum_insert hi] at ok; linarith
    have nz (i) (hi : i ∈ S) : 0 ≤ g i := by
      have h := top (S.erase i) ((mem _).2 ((card_le_card (erase_subset ..)).trans cap))
      linarith [add_sum_erase S g hi]
    by_cases spare : S.card < k
    · exact ⟨S, 0, cap, le_rfl, nz, fun i hi => ins i hi spare, Or.inr rfl⟩
    by_cases nonempty : S.Nonempty
    · obtain ⟨j, hj, low⟩ := exists_min_image S g nonempty
      refine ⟨S, g j, cap, nz j hj, low, ?_, Or.inl (by omega)⟩; intro i no
      have no' : i ∉ S.erase j := fun h => no (mem_of_mem_erase h)
      have cardPos := nonempty.card_pos
      have room : (insert i (S.erase j)).card ≤ k := by
        rw [card_insert_of_notMem no', card_erase_of_mem hj]; omega
      have h := top _ ((mem _).2 room)
      rw [sum_insert no'] at h; linarith [add_sum_erase S g hj]
    · let H := insert 0 (univ.image g); let t := H.max' (insert_nonempty ..)
      have empty := not_nonempty_iff_eq_empty.mp nonempty
      refine ⟨S, t, cap, le_max' _ _ (mem_insert_self ..), ?_, ?_, Or.inl (by omega)⟩
      · simp [empty]
      · intro i _; exact le_max' _ _ (mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ _, rfl⟩))

/-- **Increasing marginal benefit after changing the default.** In five tags there are three
unit savings in one direction and two savings of two in the other. The best losses for zero,
one and two exceptions are $3,2,0$, respectively, so the second exception saves more than
the first. This example concerns the comparator with a freely chosen default, not the
fixed-default sum of the largest favorable savings.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 18.3.4, p. 317, gives the fixed-action
benchmark. The nonconcave improvement example is proved here. -/
theorem increasing : let a := fun i : Fin 5 => if i.val < 3 then (1:ℤ) else 0
    let b := fun i : Fin 5 => if i.val < 3 then (0:ℤ) else 2
    let C := fun k => min (fixed a b k) (fixed b a k)
    C 0=3 ∧ C 1=2 ∧ C 2=0 := by decide

end MathlibExt.GameTheory.SelectiveTagOverrides
