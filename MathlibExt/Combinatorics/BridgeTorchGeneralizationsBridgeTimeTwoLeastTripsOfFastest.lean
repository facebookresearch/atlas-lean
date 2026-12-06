/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BridgeTorchTwo
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Fewest crossings of the fastest person in an optimal schedule

A weighted potential of the starting bank is a lower bound for the remaining cost plus the
fastest person's crossing count, up to an additive 7 while the torch is on the starting bank.
Together with the parity of that count, it gives a lower bound for every optimal schedule.
A recursive construction attains this bound for every positive population.

Source: Thang Pang Ern and Gerard Sayson, *Some Generalizations of the Bridge
and Torch Problem*, Journal of Integer Sequences 29 (2026), Article 26.5.6,
Proposition 6 (`jis-2026-26.5.6-prop-6`).
-/

set_option autoImplicit false

@[expose] public section

namespace MetaMathlibExt.BridgeTorchGeneralizations

open Finset

private def tripWeight (i : ℕ) : ℕ :=
  if i ≤ 3 then 5 else i / 2 + 4

private theorem trip_forward_bound (A : Finset ℕ) (hne : A.Nonempty) (hc : A.card ≤ 2)
    (hpos : ∀ i ∈ A, 0 < i) :
    ∑ i ∈ A, tripWeight i ≤ A.sup id + 7 + if 1 ∈ A then 1 else 0 := by
  have hcard := card_pos.mpr hne
  rcases (by omega : A.card = 1 ∨ A.card = 2) with h | h
  · obtain ⟨i, rfl⟩ := card_eq_one.mp h
    simp [tripWeight]
    split_ifs <;> omega
  · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp h
    have hi := hpos i (mem_insert_self _ _)
    have hj := hpos j (mem_insert_of_mem (mem_singleton_self _))
    simp [hij, tripWeight, sup_insert, max_def]
    split_ifs <;> omega

private theorem trip_return_bound (A : Finset ℕ) (hne : A.Nonempty)
    (hpos : ∀ i ∈ A, 0 < i) :
    7 ≤ (∑ i ∈ A, tripWeight i) + A.sup id + if 1 ∈ A then 1 else 0 := by
  by_cases h1 : 1 ∈ A
  · have hw := single_le_sum (f := tripWeight) (fun j _ ↦ Nat.zero_le (tripWeight j)) h1
    have hm : 1 ≤ A.sup id := le_sup (f := id) h1
    have hv : tripWeight 1 = 5 := rfl
    rw [hv] at hw
    simp only [h1, ↓reduceIte]
    omega
  · obtain ⟨i, hi⟩ := hne
    have hne1 : i ≠ 1 := fun e ↦ h1 (e ▸ hi)
    have hip := hpos i hi
    have hw := single_le_sum (f := tripWeight) (fun j _ ↦ Nat.zero_le (tripWeight j)) hi
    have hm : i ≤ A.sup id := le_sup (f := id) hi
    have : 7 ≤ tripWeight i + i := by unfold tripWeight; split <;> omega
    simp only [h1, ↓reduceIte]
    omega

private theorem trip_potential (P L : Finset ℕ) (side : Bool) (σ : List (Finset ℕ))
    (hP : 0 ∉ P) (hL : L ⊆ P) (hσ : bridgeScheduleFrom 2 P L side σ = true) :
    ∑ i ∈ L, tripWeight i ≤ scheduleCost σ + σ.countP (fun A => decide (1 ∈ A)) +
      if side then 7 else 0 := by
  induction σ generalizing L side with
  | nil =>
    simp [bridgeScheduleFrom] at hσ
    simp [hσ.1, scheduleCost]
  | cons A σ ih =>
    cases side <;> simp only [bridgeScheduleFrom, Bool.and_eq_true, decide_eq_true_eq] at hσ
    · obtain ⟨⟨hne, _, hA⟩, htail⟩ := hσ
      have hdis : Disjoint L A := disjoint_left.mpr fun _ hi ha ↦ (mem_sdiff.mp (hA ha)).2 hi
      have hh := ih (L ∪ A) true (union_subset hL (hA.trans sdiff_subset)) htail
      rw [sum_union hdis] at hh
      have hr := trip_return_bound A hne
        fun i hi ↦ Nat.pos_of_ne_zero fun e ↦ hP (e ▸ hA.trans sdiff_subset hi)
      simp only [scheduleCost, List.map_cons, List.sum_cons, List.countP_cons,
        Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, add_zero] at *
      split_ifs at * <;> omega
    · obtain ⟨⟨hne, hc, hA⟩, htail⟩ := hσ
      have hh := ih (L \ A) false (sdiff_subset.trans hL) htail
      have hf := trip_forward_bound A hne hc
        fun i hi ↦ Nat.pos_of_ne_zero fun e ↦ hP (e ▸ hL (hA hi))
      rw [← sum_sdiff (f := tripWeight) hA]
      simp only [scheduleCost, List.map_cons, List.sum_cons, List.countP_cons,
        Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq, add_zero] at *
      split_ifs at * <;> omega

private theorem fastest_parity (c : ℕ) (P L : Finset ℕ) (side : Bool)
    (σ : List (Finset ℕ)) (hσ : bridgeScheduleFrom c P L side σ = true) :
    σ.countP (fun A => decide (1 ∈ A)) % 2 = if 1 ∈ L then 1 else 0 := by
  induction σ generalizing L side with
  | nil =>
    simp [bridgeScheduleFrom] at hσ
    simp [hσ.1]
  | cons A σ ih =>
    cases side <;> simp only [bridgeScheduleFrom, Bool.and_eq_true, decide_eq_true_eq] at hσ
    · have hh := ih (L ∪ A) true hσ.2
      have hA := hσ.1.2.2
      by_cases ha : 1 ∈ A
      · have hl : 1 ∉ L := (mem_sdiff.mp (hA ha)).2
        simp [ha, hl] at hh ⊢
        omega
      · simpa [List.countP_cons, ha] using hh
    · have hh := ih (L \ A) false hσ.2
      have hA := hσ.1.2.2
      by_cases ha : 1 ∈ A
      · have hl : 1 ∈ L := hA ha
        simp [ha, hl] at hh ⊢
        omega
      · simpa [List.countP_cons, ha] using hh

private theorem fastest_count_le_cost (σ : List (Finset ℕ)) :
    σ.countP (fun A => decide (1 ∈ A)) ≤ scheduleCost σ := by
  induction σ with
  | nil => simp [scheduleCost]
  | cons A σ ih =>
    unfold scheduleCost at ih
    by_cases h1 : 1 ∈ A
    · have hm : 1 ≤ A.sup id := le_sup (f := id) h1
      simp [scheduleCost, h1]
      omega
    · simp [scheduleCost, h1]
      omega

private theorem optimum_step (n : ℕ) (hn : 2 ≤ n) :
    bridgeTime 2 (n + 2) = bridgeTime 2 n + (n + 2) + 5 := by
  have h₁ := bridgeTime_two_closed_form n hn
  have h₂ := bridgeTime_two_closed_form (n + 2) (by omega)
  have h : (bridgeTime 2 (n + 2) : ℝ) = (bridgeTime 2 n : ℝ) + (n + 2) + 5 := by
    rw [h₁, h₂, pow_add]
    push_cast
    norm_num
    ring
  exact_mod_cast h

private def tripTotal (n : ℕ) : ℕ := ∑ i ∈ Icc 1 n, tripWeight i

private theorem tripTotal_step (n : ℕ) (hn : 2 ≤ n) :
    tripTotal (n + 2) = tripTotal n + (n + 2) + 7 := by
  unfold tripTotal
  rw [sum_Icc_succ_top (b := n + 1) (by omega), sum_Icc_succ_top (b := n) (by omega)]
  unfold tripWeight
  split_ifs <;> omega

private theorem tripTotal_optimum (n : ℕ) (hn : 2 ≤ n) :
    tripTotal n = bridgeTime 2 n + n + 6 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k using Nat.twoStepInduction with
  | zero =>
    have h := bridgeTime_two_closed_form 2 (by decide)
    norm_num at h
    have ht : bridgeTime 2 2 = 2 := by exact_mod_cast h
    rw [ht]
    decide
  | one =>
    have h := bridgeTime_two_closed_form 3 (by decide)
    norm_num at h
    have ht : bridgeTime 2 3 = 6 := by exact_mod_cast h
    rw [ht]
    decide
  | more k ih _ =>
    rw [tripTotal_step (k + 2) (by omega), optimum_step (k + 2) (by omega), ih (by omega)]
    omega

private theorem schedule_enlarge (P Q L : Finset ℕ) (side : Bool) (σ : List (Finset ℕ))
    (hPQ : P ⊆ Q) (hσ : bridgeScheduleFrom 2 P L side σ = true) :
    bridgeScheduleFrom 2 Q L side σ = true := by
  induction σ generalizing L side with
  | nil => exact hσ
  | cons A σ ih =>
    cases side <;> simp only [bridgeScheduleFrom, Bool.and_eq_true, decide_eq_true_eq] at *
    · exact ⟨⟨hσ.1.1, hσ.1.2.1, hσ.1.2.2.trans (sdiff_subset_sdiff_left L hPQ)⟩,
        ih _ _ hσ.2⟩
    · exact ⟨hσ.1, ih _ _ hσ.2⟩

private theorem extend_optimal (n : ℕ) (hn : 2 ≤ n) (σ : List (Finset ℕ))
    (hσ : IsBridgeSchedule 2 n σ) (hcost : scheduleCost σ = bridgeTime 2 n)
    (hcount : σ.countP (fun A => decide (1 ∈ A)) = 2 * ((n + 1) / 2) - 1) :
    ∃ τ, IsBridgeSchedule 2 (n + 2) τ ∧ scheduleCost τ = bridgeTime 2 (n + 2) ∧
      τ.countP (fun A => decide (1 ∈ A)) = 2 * ((n + 2 + 1) / 2) - 1 := by
  let τ := {1, 2} :: {2} :: {n + 1, n + 2} :: {1} :: σ
  have hPQ : Icc 1 n ⊆ Icc 1 (n + 2) := Icc_subset_Icc_right (by omega)
  have htail := schedule_enlarge (Icc 1 n) (Icc 1 (n + 2)) (Icc 1 n) true σ hPQ hσ
  have hbank : ((Icc 1 (n + 2) \ {1, 2}) ∪ {2}) \ {n + 1, n + 2} ∪ {1} = Icc 1 n := by
    ext i
    simp only [mem_union, mem_sdiff, mem_Icc, mem_insert, mem_singleton]
    omega
  refine ⟨τ, ?_, ?_, ?_⟩
  · simp only [IsBridgeSchedule, τ, bridgeScheduleFrom, Bool.and_eq_true,
      decide_eq_true_eq, hbank, htail, and_true]
    simp [insert_subset_iff, mem_sdiff, mem_Icc]
    omega
  · rw [optimum_step n hn, ← hcost]
    simp [scheduleCost, τ, sup_insert]
    omega
  · have h0 : n ≠ 0 := by omega
    simp [τ, hcount, h0]
    omega

private theorem singleton_optimal :
    IsBridgeSchedule 2 1 [{1}] ∧ scheduleCost [{1}] = bridgeTime 2 1 := by
  have hs : IsBridgeSchedule 2 1 [{1}] := by unfold IsBridgeSchedule; decide
  have hu : bridgeTime 2 1 ≤ 1 := by simpa [scheduleCost] using bridgeTime_le_scheduleCost hs
  obtain ⟨σ, hσ, heq⟩ := Nat.sInf_mem
    (s := {t | ∃ σ, IsBridgeSchedule 2 1 σ ∧ scheduleCost σ = t}) ⟨1, [{1}], hs, by decide⟩
  have hp := fastest_parity 2 (Icc 1 1) (Icc 1 1) true σ hσ
  have hc := fastest_count_le_cost σ
  simp only [mem_Icc, le_refl, and_self, ↓reduceIte] at hp
  change scheduleCost σ = bridgeTime 2 1 at heq
  have ht : bridgeTime 2 1 = 1 := by omega
  exact ⟨hs, by simp [scheduleCost, ht]⟩

private theorem optimal_attainment (n : ℕ) (hn : 1 ≤ n) :
    ∃ σ, IsBridgeSchedule 2 n σ ∧ scheduleCost σ = bridgeTime 2 n ∧
      σ.countP (fun A => decide (1 ∈ A)) = 2 * ((n + 1) / 2) - 1 := by
  by_cases h1 : n = 1
  · subst n
    exact ⟨[{1}], singleton_optimal.1, singleton_optimal.2, by decide⟩
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn2
    induction k using Nat.twoStepInduction with
    | zero =>
      refine ⟨[{1, 2}], by unfold IsBridgeSchedule; decide, ?_, by decide⟩
      have h := bridgeTime_two_closed_form 2 (by decide)
      norm_num at h
      change 2 = bridgeTime 2 2
      exact_mod_cast h.symm
    | one =>
      refine ⟨[{1, 2}, {1}, {1, 3}], by unfold IsBridgeSchedule; decide, ?_, by decide⟩
      have h := bridgeTime_two_closed_form 3 (by decide)
      norm_num at h
      change 6 = bridgeTime 2 3
      exact_mod_cast h.symm
    | more k ih _ =>
      obtain ⟨σ, hσ, hcost, hcount⟩ := ih (by omega) (by omega) (by omega)
      exact extend_optimal (k + 2) (by omega) σ hσ hcost hcount

/-- **Fewest crossings of the fastest person in an optimal schedule.** For bridge capacity $2$
and $n \ge 1$ people $1, \dots, n$ (person $i$ has crossing time $i$), the least number $a(n)$
of crossings that include person $1$, taken over all optimal schedules (complete schedules
whose total time equals the optimal crossing time $T(n)$), is $a(n) = 2\lceil n/2 \rceil - 1$.
Crossings in both directions are counted.

This reads the paper's $a(n)$ as a minimum over optimal schedules (the paper discusses the
non-uniqueness of optimal schedules); over all schedules the minimum would be $1$.

Source: Thang Pang Ern and Gerard Sayson, *Some Generalizations of the Bridge
and Torch Problem*, Journal of Integer Sequences 29 (2026), Article 26.5.6,
Proposition 6 (`jis-2026-26.5.6-prop-6`). -/
public theorem bridgeTime_two_least_trips_of_fastest (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {a | ∃ σ, IsBridgeSchedule 2 n σ ∧ scheduleCost σ = bridgeTime 2 n ∧
        σ.countP (fun A => decide (1 ∈ A)) = a} (2 * ((n + 1) / 2) - 1) := by
  refine ⟨optimal_attainment n hn, ?_⟩
  rintro a ⟨σ, hσ, hcost, rfl⟩
  have hp := fastest_parity 2 (Icc 1 n) (Icc 1 n) true σ hσ
  simp only [mem_Icc, le_refl, hn, and_self, ↓reduceIte] at hp
  by_cases hn2 : 2 ≤ n
  · have hb := trip_potential (Icc 1 n) (Icc 1 n) true σ (by simp) Subset.rfl hσ
    change tripTotal n ≤ scheduleCost σ + σ.countP (fun A => decide (1 ∈ A)) + 7 at hb
    rw [tripTotal_optimum n hn2, hcost] at hb
    omega
  · have : n = 1 := by omega
    subst n
    omega

end MetaMathlibExt.BridgeTorchGeneralizations
