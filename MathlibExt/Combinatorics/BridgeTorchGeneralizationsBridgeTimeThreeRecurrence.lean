/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BridgeTorchTwo
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.BridgeTorchReturnInequality
import MathlibExt.Combinatorics.BridgeTorchThreeUpperBound

/-! # Six-step recurrence for bridge capacity three

The crossing inequalities give a rational potential bound for arbitrary schedules. For
`n ≥ 13`, this bound and the closed-form upper bound at `n - 6` give the lower inequality
of the recurrence by integrality. The six-step construction gives the upper inequality.

Source: Thang Pang Ern and Gerard Sayson, *Some Generalizations of the Bridge
and Torch Problem*, Journal of Integer Sequences 29 (2026), Article 26.5.6,
Corollary 21 (`jis-2026-26.5.6-cor-21`).
-/

set_option autoImplicit false

namespace MetaMathlibExt.BridgeTorchGeneralizations

open Finset

private def potential (i : ℕ) : ℚ := bridgeWeight i - i + 9 / 2

private theorem crossing_bounds (A : Finset ℕ) (hne : A.Nonempty)
    (hc : A.card ≤ 3) (hpos : 0 ∉ A) :
    (∑ i ∈ A, potential i) ≤ ((A.sup id : ℕ) : ℚ) + 9 / 2 ∧
      9 / 2 ≤ (∑ i ∈ A, potential i) + ((A.sup id : ℕ) : ℚ) := by
  have hmax : A.max' hne = A.sup id := by
    rw [max'_eq_sup', sup'_eq_sup]
  have hf := bridgeWeight_local_inequality A hne hc hpos
  have hr := bridgeWeight_return_inequality A hne hc hpos
  rw [hmax] at hf hr
  simp only [sum_sub_distrib] at hr
  simp only [potential, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul]
  constructor <;> linarith

private theorem potential_bound {P L : Finset ℕ} {side : Bool} {σ : List (Finset ℕ)}
    (hP : 0 ∉ P) (hL : L ⊆ P) (hσ : bridgeScheduleFrom 3 P L side σ = true) :
    (∑ i ∈ L, potential i) ≤ (scheduleCost σ : ℚ) + (if side then 9 / 2 else 0) := by
  induction σ generalizing L side with
  | nil =>
    simp [bridgeScheduleFrom] at hσ
    simp [hσ.1, hσ.2, scheduleCost]
  | cons A σ ih =>
    cases side <;> simp only [bridgeScheduleFrom, Bool.and_eq_true, decide_eq_true_eq] at hσ
    · obtain ⟨⟨hne, hc, hA⟩, htail⟩ := hσ
      have hdis : Disjoint L A := disjoint_left.mpr fun _ hi ha => (mem_sdiff.mp (hA ha)).2 hi
      have hh := ih (union_subset hL (hA.trans sdiff_subset)) htail
      rw [sum_union hdis] at hh
      have hr := (crossing_bounds A hne hc fun hz => hP (sdiff_subset (hA hz))).2
      simp only [scheduleCost, List.map_cons, List.sum_cons, Nat.cast_add,
        Bool.false_eq_true, ↓reduceIte, add_zero] at *
      linarith
    · obtain ⟨⟨hne, hc, hA⟩, htail⟩ := hσ
      have hh := ih (sdiff_subset.trans hL) htail
      have hf := (crossing_bounds A hne hc fun hz => hP (hL (hA hz))).1
      rw [← sum_sdiff (f := potential) hA]
      simp only [scheduleCost, List.map_cons, List.sum_cons, Nat.cast_add,
        Bool.false_eq_true, ↓reduceIte, add_zero] at *
      linarith

private theorem potential_sum (n : ℕ) (hn : 7 ≤ n) :
    (∑ i ∈ Icc 1 n, potential i) = (n : ℚ) ^ 2 / 6 + 2 * n - 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : 7 ≤ n
    · rw [sum_Icc_succ_top (by omega), ih h, potential,
        bridgeWeight_of_seven_le _ hn]
      push_cast
      ring
    · have he : n = 6 := by omega
      subst n
      rw [show Icc 1 7 = ({1, 2, 3, 4, 5, 6, 7} : Finset ℕ) by decide]
      norm_num [potential, bridgeWeight, Finset.sum_insert]

private theorem exists_completion (S P : Finset ℕ) (h1 : 1 ∈ P)
    (hS : S ⊆ P) (hnot : 1 ∉ S) :
    ∃ σ, bridgeScheduleFrom 3 P (insert 1 S) true σ = true := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨[{1}], by simp [bridgeScheduleFrom]⟩
  | @insert a S ha ih =>
    have ha1 : a ≠ 1 := by intro h; subst a; exact hnot (mem_insert_self _ _)
    obtain ⟨σ, hσ⟩ := ih (insert_subset_iff.mp hS).2 fun h => hnot (mem_insert_of_mem h)
    have hbank : (insert 1 (insert a S) \ {1, a}) ∪ {1} = insert 1 S := by
      ext i
      simp only [mem_union, mem_sdiff, mem_insert, mem_singleton]
      aesop
    refine ⟨{1, a} :: {1} :: σ, ?_⟩
    simp only [bridgeScheduleFrom, Bool.and_eq_true, decide_eq_true_eq, hbank, hσ, and_true]
    simp [insert_subset_iff, mem_sdiff, h1, ha1, Ne.symm ha1]

private theorem bridgeTime_lower (n : ℕ) (hn : 7 ≤ n) :
    (n : ℝ) ^ 2 / 6 + 2 * n - 11 / 2 ≤ (bridgeTime 3 n : ℝ) := by
  have h1 : 1 ∈ Icc 1 n := mem_Icc.mpr ⟨le_rfl, by omega⟩
  obtain ⟨τ, hτ⟩ := exists_completion ((Icc 1 n).erase 1) (Icc 1 n) h1
    (erase_subset _ _) (notMem_erase _ _)
  rw [insert_erase h1] at hτ
  obtain ⟨σ, hσ, hcost⟩ := Nat.sInf_mem
    (s := {t | ∃ σ, IsBridgeSchedule 3 n σ ∧ scheduleCost σ = t}) ⟨_, τ, hτ, rfl⟩
  change scheduleCost σ = bridgeTime 3 n at hcost
  have h := potential_bound (by simp : 0 ∉ Icc 1 n) Subset.rfl hσ
  rw [potential_sum n hn, hcost] at h
  simp only [↓reduceIte] at h
  have hrat : (n : ℚ) ^ 2 / 6 + 2 * n - 11 / 2 ≤ (bridgeTime 3 n : ℚ) := by linarith
  have hreal := (Rat.cast_le (K := ℝ)).mpr hrat
  simpa only [Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_ofNat, Rat.cast_natCast] using hreal

@[expose] public section

/-- **Six-step recurrence for capacity three.** Let $T_3(n)$ be the optimal crossing time of
$n$ people with crossing times $1, \dots, n$ on a bridge of capacity $3$ with one torch. For
every $n \ge 13$, $T_3(n) = T_3(n - 6) + 2n + 6$.

Source: Thang Pang Ern and Gerard Sayson, *Some Generalizations of the Bridge
and Torch Problem*, Journal of Integer Sequences 29 (2026), Article 26.5.6,
Corollary 21 (`jis-2026-26.5.6-cor-21`). -/
public theorem bridgeTime_three_recurrence (n : ℕ) (hn : 13 ≤ n) :
    bridgeTime 3 n = bridgeTime 3 (n - 6) + 2 * n + 6 := by
  apply le_antisymm (bridgeTime_three_le_sub_six n (by omega))
  have hl := bridgeTime_lower n (by omega)
  have hu := bridgeTime_three_le_closed_form (n - 6) (by omega)
  have hgap := (closedForm_U_integral_and_near_V (n - 6) (by omega)).2.2
  have hn6 : (n : ℝ) = (n - 6 : ℕ) + 6 := by
    exact_mod_cast (Nat.sub_add_cancel (by omega : 6 ≤ n)).symm
  have hstep : (n : ℝ) ^ 2 / 6 + 2 * n - 11 / 2 =
      (n - 6 : ℕ) ^ 2 / 6 + 2 * (n - 6 : ℕ) - 11 / 2 + (2 * n + 6 : ℕ) := by
    push_cast
    rw [hn6]
    ring
  rw [hstep] at hl
  push_cast at hl
  have hlt : ((bridgeTime 3 (n - 6) + 2 * n + 6 : ℕ) : ℝ) < bridgeTime 3 n + 1 := by
    push_cast
    linarith
  have hnat : bridgeTime 3 (n - 6) + 2 * n + 6 < bridgeTime 3 n + 1 := by exact_mod_cast hlt
  omega

end

end MetaMathlibExt.BridgeTorchGeneralizations
