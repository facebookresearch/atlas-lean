/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Fintype.Fin

/-!
# A fixed list of switches for routing permutations

One block offers a switch between every ordered pair of distinct wire positions. Repeating the
block once per wire is enough: each permutation can be written as a product of at most that many
swaps, and one swap can be selected in each block while the remaining wires pass straight through.
This supplies a routing order for the free-turn replacement of the high-degree apex.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost

/- One block of available two-wire switches, in a fixed order. -/
def switchBlock (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (i ≠ j)).map fun j => (i, j)

/-- **Fixed switch schedule for routing permutations.**
For `n` wire positions the schedule is `n` copies of the same block. Each block lists all
ordered pairs of distinct positions, in increasing order of the first index and then the
second. A pair prescribes a switch between those two positions.

Source: introduced here. -/
def switchSchedule (n : ℕ) : List (Fin n × Fin n) :=
  (List.replicate n (switchBlock n)).flatten

/- The switch schedule has at most a cubic number of layers in the wire count. -/
theorem switchSchedule_length_le (n : ℕ) : (switchSchedule n).length ≤ n ^ 3 := by
  let outgoing (i : Fin n) :=
    ((List.finRange n).filter fun j => decide (i ≠ j)).map fun j => (i, j)
  have hcount (l : List (Fin n)) : (l.flatMap outgoing).length ≤ l.length * n := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have hi : (outgoing i).length ≤ n := by
        unfold outgoing
        rw [List.length_map]
        simpa only [List.length_finRange] using
          List.length_filter_le (fun j : Fin n => decide (i ≠ j)) (List.finRange n)
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, one_mul]
      calc
        (outgoing i).length + (l.flatMap outgoing).length ≤ n + l.length * n :=
          Nat.add_le_add hi ih
        _ = l.length * n + n := Nat.add_comm _ _
  have hblock : (switchBlock n).length ≤ n * n := by
    simpa only [switchBlock, List.length_finRange] using hcount (List.finRange n)
  calc
    (switchSchedule n).length = n * (switchBlock n).length := by
      simp [switchSchedule]
    _ ≤ n * (n * n) := Nat.mul_le_mul_left _ hblock
    _ = n ^ 3 := by simp [pow_succ, mul_assoc]

/- Every scheduled switch acts between two distinct wires. -/
theorem switchSchedule_ne {n : ℕ} {p : Fin n × Fin n} (hp : p ∈ switchSchedule n) :
    p.1 ≠ p.2 := by
  simp only [switchSchedule, List.mem_flatten] at hp
  obtain ⟨block, hblock, hp⟩ := hp
  have hb : block = switchBlock n := (List.mem_replicate.mp hblock).2
  subst block
  rcases p with ⟨i, j⟩
  simpa [switchBlock] using hp

private theorem mem_switchBlock {n : ℕ} (i j : Fin n) :
    (i, j) ∈ switchBlock n ↔ i ≠ j := by
  simp [switchBlock]

private theorem sublist_repeat_of_mem {α : Type*} (block : List α) (b : ℕ) (moves : List α)
    (hlen : moves.length ≤ b) (hmem : ∀ a ∈ moves, a ∈ block) :
    moves.Sublist (List.replicate b block).flatten := by
  induction b generalizing moves with
  | zero =>
    have hm : moves = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hm]
  | succ b ih =>
    cases moves with
    | nil => simp
    | cons move moves =>
      have hhead : [move].Sublist block := List.singleton_sublist.mpr (hmem move (by simp))
      have htail := ih moves (by simp at hlen; omega) (fun a ha => hmem a (by simp [ha]))
      rw [List.replicate_succ, List.flatten_cons]
      exact hhead.append htail

private theorem exists_swap_list_le_card_support {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    ∃ moves : List (α × α), moves.length ≤ σ.support.card ∧
      (∀ p ∈ moves, p.1 ≠ p.2) ∧ (moves.map fun p => Equiv.swap p.1 p.2).prod = σ := by
  generalize h : σ.support.card = k
  induction k using Nat.strong_induction_on generalizing σ with
  | ind k ih =>
    by_cases hσ : σ = 1
    · exact ⟨[], by simp [hσ]⟩
    · have hs : σ.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr
        (fun he => hσ (Equiv.Perm.support_eq_empty_iff.mp he))
      obtain ⟨i, hi⟩ := hs
      have hmove := Equiv.Perm.mem_support.mp hi
      let τ := Equiv.swap i (σ i) * σ
      have hlt : τ.support.card < k := h ▸ Equiv.Perm.card_support_swap_mul hmove
      obtain ⟨moves, hm, hdistinct, hprod⟩ := ih τ.support.card hlt τ rfl
      refine ⟨(i, σ i) :: moves, ?_, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hmove.symm
        · exact hdistinct _ hp
      · rw [List.map_cons, List.prod_cons, hprod]
        change Equiv.swap i (σ i) * (Equiv.swap i (σ i) * σ) = σ
        have hsq : Equiv.swap i (σ i) * Equiv.swap i (σ i) = (1 : Equiv.Perm α) := by
          rw [Equiv.Perm.mul_def, Equiv.swap_swap, ← Equiv.Perm.one_def]
        rw [← mul_assoc, hsq, one_mul]

/-- **A sublist of the fixed switch schedule realizes any permutation.**
Every permutation of the wire positions is obtained by selecting some of the switches in the
fixed schedule, taking the product in list order.

Source: derived here. -/
theorem exists_swap_sublist_switchSchedule {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∃ moves : List (Fin n × Fin n), moves.Sublist (switchSchedule n) ∧
      (moves.map fun p => Equiv.swap p.1 p.2).prod = σ := by
  obtain ⟨moves, hlen, hdistinct, hprod⟩ := exists_swap_list_le_card_support σ
  have hcard : σ.support.card ≤ n := by simpa using Finset.card_le_univ σ.support
  exact ⟨moves, sublist_repeat_of_mem (switchBlock n) n moves (hlen.trans hcard)
    (fun p hp => (mem_switchBlock p.1 p.2).mpr (hdistinct p hp)), hprod⟩

private theorem cycleType_of_fixedPointFree_involutive {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hinv : Function.Involutive σ) (hfix : ∀ i, σ i ≠ i) :
    σ.cycleType = Multiset.replicate (n / 2) 2 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : σ ^ 2 = 1 := by
    apply Equiv.ext
    intro i
    simpa only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using hinv i
  have ht := Equiv.Perm.cycleType_of_pow_prime_eq_one hp
  have hs : σ.support = Finset.univ := Finset.eq_univ_of_forall
    (fun i => Equiv.Perm.mem_support.mpr (hfix i))
  have hn := Equiv.Perm.sum_cycleType σ
  rw [hs, Finset.card_univ, Fintype.card_fin, ht, Multiset.sum_replicate] at hn
  have hn' : σ.cycleType.card * 2 = n := by
    simpa only [nsmul_eq_mul, Nat.cast_id] using hn
  have hcard : σ.cycleType.card = n / 2 := by omega
  rw [ht, hcard]

/-- **The fixed switch schedule routes one pairing to another.**
For any two complete pairings of the wires there is a selection of switches that sends paired
inputs to paired outputs. A complete pairing is a fixed-point-free involution.

Source: derived here. -/
theorem exists_pairing_route_switchSchedule {n : ℕ} (input output : Equiv.Perm (Fin n))
    (hi : Function.Involutive input) (ho : Function.Involutive output)
    (hfi : ∀ i, input i ≠ i) (hfo : ∀ i, output i ≠ i) :
    ∃ moves : List (Fin n × Fin n), moves.Sublist (switchSchedule n) ∧
      ∀ i, (moves.map fun p => Equiv.swap p.1 p.2).prod (input i) =
        output ((moves.map fun p => Equiv.swap p.1 p.2).prod i) := by
  have hc : input.cycleType = output.cycleType :=
    (cycleType_of_fixedPointFree_involutive input hi hfi).trans
      (cycleType_of_fixedPointFree_involutive output ho hfo).symm
  obtain ⟨σ, hσ⟩ := isConj_iff.mp (Equiv.Perm.isConj_iff_cycleType_eq.mpr hc)
  have h := congrArg (fun π => π * σ) hσ
  have hh : σ * input = output * σ := by simpa [mul_assoc] using h
  obtain ⟨moves, hmoves, hm⟩ := exists_swap_sublist_switchSchedule σ
  refine ⟨moves, hmoves, fun i => ?_⟩
  rw [hm]
  exact congrArg (fun π : Equiv.Perm (Fin n) => π i) hh

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost
