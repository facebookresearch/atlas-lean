/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.AverageReward
public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyStationary
public import CSLibExt.Algorithms.Lean.MDP.ValueIteration
public import Mathlib.Order.LiminfLimsup
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Client tests for average reward verification.
-/

@[expose] public section

open Filter Topology

namespace Cslib.Algorithms.Lean.MarkovDecision

namespace AverageRewardTests

open HistoryPolicy

/-- One state, two actions; reward 1 for `true`, 0 for `false`. -/
def blockMDP : MDP Unit Bool ℝ where
  reward _ a := if a then 1 else 0
  prob _ _ _ := 1

theorem blockMDP_stochastic : blockMDP.Stochastic :=
  ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [blockMDP]⟩

/-- Block endpoints: `T 0 = 0` and `T 1 = 1` are base cases; the product recurrence `T (i + 1) = (i + 2) * T i` holds for `i ≥ 1` only. -/
def blockT : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | (n + 2) => (n + 3) * blockT (n + 1)

theorem blockT_succ_pos (n : ℕ) : 0 < blockT (n + 1) := by
  have hbase : blockT 1 = 1 := rfl
  induction n with
  | zero =>
    show 0 < blockT 1
    rw [hbase]
    exact Nat.succ_pos 0
  | succ n ih =>
    have hfac : 0 < n + 3 := Nat.succ_pos _
    have heq : blockT (n + 2) = (n + 3) * blockT (n + 1) := rfl
    show 0 < blockT (n + 2)
    rw [heq]
    exact Nat.mul_pos hfac ih

/-- Block index of stage `t`: first `j ≥ 2` with `t < blockT j`, else `0`. -/
def blockIdx (t : ℕ) : ℕ :=
  ((List.range (t + 3)).find? (fun j => decide (2 ≤ j ∧ t < blockT j))).getD 0

/-- Numeric values of the first-match block index on stages 1 through 12. -/
theorem blockIdx_first_values :
    blockIdx 1 = 2 ∧ blockIdx 2 = 2 ∧ blockIdx 3 = 3 ∧
    blockIdx 4 = 3 ∧ blockIdx 5 = 3 ∧ blockIdx 6 = 3 ∧
    blockIdx 7 = 3 ∧ blockIdx 8 = 3 ∧ blockIdx 9 = 3 ∧
    blockIdx 10 = 3 ∧ blockIdx 11 = 3 ∧ blockIdx 12 = 4 := by
  decide

/-- Block policy: stage 0 plays `false`; otherwise plays `i mod 2` at block `i`. -/
noncomputable def blockPolicy :
    HistoryPolicy (fun _ : Unit => (Set.univ : Set Bool)) where
  actionLaw t _ :=
    if t = 0 then PMF.pure false
    else PMF.pure (decide ((blockIdx t) % 2 = 1))
  available_mass _ _ _ ha := (ha (Set.mem_univ _)).elim

/-- The policy ignores its history: for every correctly typed history `h`, and only among stages 1 through 12 considered here, action mass is pure `Bool true` exactly for `3 ≤ t < 12`, else `false`; later odd blocks play `true` too. -/
theorem blockPolicy_actionLaw (t : ℕ) (h : History Unit Bool t)
    (h1 : 1 ≤ t) (h12 : t ≤ 12) :
    blockPolicy.actionLaw t h =
      PMF.pure (decide (3 ≤ t ∧ t < 12)) := by
  have _hvals := blockIdx_first_values
  interval_cases t <;> rfl

/-- Even-block endpoint mean is at most `1/(i+1)`, for even `i` with `2 ≤ i`. -/
theorem blockPolicy_even_bound (i : ℕ) (hi : Even i) (h2 : 2 ≤ i) :
    meanReward blockMDP blockMDP_stochastic blockPolicy () (blockT i) ≤
      1 / (i + 1 : ℝ) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  set L : ℕ := blockT (j + 1) with hLdef
  set H : ℕ := blockT (j + 2) with hHdef
  have hLpos : 0 < L := blockT_succ_pos j
  have hHeq : H = (j + 3) * L := rfl
  have hstep : ∀ n, blockT n ≤ blockT (n + 1) := by
    intro n
    match n with
    | 0 => show blockT 0 ≤ blockT 1; decide
    | 1 => show blockT 1 ≤ blockT 2; decide
    | n + 2 =>
      show blockT (n + 2) ≤ blockT (n + 3)
      have heq : blockT (n + 3) = (n + 4) * blockT (n + 2) := rfl
      rw [heq]
      have h1 : 1 ≤ n + 4 := by omega
      calc blockT (n + 2) = 1 * blockT (n + 2) := by rw [one_mul]
        _ ≤ (n + 4) * blockT (n + 2) := by
          apply Nat.mul_le_mul_right _ h1
  have hmono : Monotone blockT := monotone_nat_of_le_succ hstep
  have hge : ∀ n, n ≤ blockT (n + 1) := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hpos : 0 < blockT (n + 1) := blockT_succ_pos n
      have heq : blockT (n + 2) = (n + 3) * blockT (n + 1) := rfl
      have hle1 : n + 1 ≤ n + 3 := by omega
      have hle2 : n + 3 ≤ (n + 3) * blockT (n + 1) :=
        Nat.le_mul_of_pos_right (n + 3) hpos
      show n + 1 ≤ blockT (n + 2)
      rw [heq]
      exact hle1.trans hle2
  have hjL : j ≤ L := by
    have := hge j
    omega
  have hLH : L ≤ H := by
    rw [hHeq]
    have h1 : 1 ≤ j + 3 := by omega
    calc L = 1 * L := by rw [one_mul]
      _ ≤ (j + 3) * L := Nat.mul_le_mul_right L h1
  have hHITE : ∀ t, L ≤ t → t < H → blockIdx t = j + 2 := by
    intro t hLt hHt
    have hmem : j + 2 < t + 3 := by omega
    have hpred : (fun k => decide (2 ≤ k ∧ t < blockT k)) (j + 2) = true := by
      simp only [decide_eq_true_eq]
      refine ⟨by omega, ?_⟩
      show t < blockT (j + 2)
      omega
    have hbefore : ∀ k, k < j + 2 → (!(fun k => decide (2 ≤ k ∧ t < blockT k)) k) = true := by
      intro k hk
      have hneg : ¬ (2 ≤ k ∧ t < blockT k) := by
        intro hcon
        obtain ⟨hk2, hkt⟩ := hcon
        have hkle : k ≤ j + 1 := by omega
        have hBk : blockT k ≤ L := by
          have := hmono hkle
          omega
        omega
      simp [hneg]
    have hsome : ((List.range (t + 3)).find? (fun k => decide (2 ≤ k ∧ t < blockT k))) = some (j + 2) := by
      rw [List.find?_range_eq_some]
      refine ⟨hpred, List.mem_range.mpr hmem, ?_⟩
      intro k hk
      exact hbefore k hk
    simp only [blockIdx, hsome, Option.getD_some]
  have hact : ∀ (t : ℕ) (x : History Unit Bool t),
      blockPolicy.actionLaw t x = PMF.pure (decide ((blockIdx t) % 2 = 1)) := by
    intro t x
    have heq : blockPolicy.actionLaw t x =
        (if t = 0 then PMF.pure false else PMF.pure (decide ((blockIdx t) % 2 = 1))) := rfl
    rw [heq]
    by_cases ht : t = 0
    · subst ht
      have h0 : blockIdx 0 = 2 := by decide
      rw [h0]
      rfl
    · rw [if_neg ht]
  have hexp : ∀ t, blockPolicy.expectedReward blockMDP blockMDP_stochastic () t =
      (if decide ((blockIdx t) % 2 = 1) then (1 : ℝ) else 0) := by
    intro t
    have htower := HistoryPolicy.sum_law_succ_mul blockMDP blockMDP_stochastic
      blockPolicy () t (fun x a _ => blockMDP.reward (History.last t x) a)
    unfold HistoryPolicy.expectedReward
    rw [htower]
    have hinner : ∀ x : History Unit Bool t,
        (∑ a : Bool, ((blockPolicy.actionLaw t x a).toReal *
          ∑ s : Unit, blockMDP.prob (History.last t x) a s * blockMDP.reward (History.last t x) a)) =
        (if decide ((blockIdx t) % 2 = 1) then (1 : ℝ) else 0) := by
      intro x
      rw [hact t x]
      rw [Fintype.sum_bool]
      by_cases hb : decide ((blockIdx t) % 2 = 1) = true
      · simp only [hb, if_true]
        simp [blockMDP, hb, Fintype.sum_unique]
      · have hbF : decide ((blockIdx t) % 2 = 1) = false := by
          simp [hb]
        simp only [hbF, if_false]
        simp [blockMDP, hbF, Fintype.sum_unique]
    have hsum : ∑ x : History Unit Bool t,
        (HistoryPolicy.law blockMDP blockMDP_stochastic blockPolicy () t x).toReal = 1 :=
      (isRowStochastic_ofPMF (fun _ : Unit =>
        HistoryPolicy.law blockMDP blockMDP_stochastic blockPolicy () t)).2 ()
    have hind : (if decide ((blockIdx t) % 2 = 1) then (1 : ℝ) else 0) =
        ((if decide ((blockIdx t) % 2 = 1) then (1 : ℝ) else 0)) := rfl
    calc ∑ x : History Unit Bool t, (HistoryPolicy.law blockMDP blockMDP_stochastic blockPolicy () t x).toReal *
          (∑ a : Bool, ((blockPolicy.actionLaw t x a).toReal *
            ∑ s : Unit, blockMDP.prob (History.last t x) a s * blockMDP.reward (History.last t x) a))
        = ∑ x : History Unit Bool t, (if decide ((blockIdx t) % 2 = 1) then (1 : ℝ) else 0) *
          (HistoryPolicy.law blockMDP blockMDP_stochastic blockPolicy () t x).toReal := by
          apply Finset.sum_congr rfl
          intro x _
          rw [hinner x, mul_comm]
      _ = (if decide ((blockIdx t) % 2 = 1) then (1 : ℝ) else 0) *
          ∑ x : History Unit Bool t, (HistoryPolicy.law blockMDP blockMDP_stochastic blockPolicy () t x).toReal := by
          rw [Finset.mul_sum]
      _ = (if decide ((blockIdx t) % 2 = 1) then (1 : ℝ) else 0) := by
          rw [hsum, mul_one]
  have h01 : ∀ t, 0 ≤ blockPolicy.expectedReward blockMDP blockMDP_stochastic () t ∧
      blockPolicy.expectedReward blockMDP blockMDP_stochastic () t ≤ 1 := by
    intro t
    rw [hexp t]
    by_cases hb : decide ((blockIdx t) % 2 = 1) = true <;> simp [hb]
  have hlate0 : ∀ t, L ≤ t → t < H →
      blockPolicy.expectedReward blockMDP blockMDP_stochastic () t = 0 := by
    intro t hLt hHt
    rw [hexp t, hHITE t hLt hHt]
    have hmod : (j + 2) % 2 = 0 := Nat.even_iff.mp hi
    simp [hmod]
  have hsplit : ∑ t ∈ Finset.range H,
        blockPolicy.expectedReward blockMDP blockMDP_stochastic () t =
      ∑ t ∈ Finset.range L,
        blockPolicy.expectedReward blockMDP blockMDP_stochastic () t +
      ∑ t ∈ Finset.Ico L H,
        blockPolicy.expectedReward blockMDP blockMDP_stochastic () t :=
    (Finset.sum_range_add_sum_Ico (fun t =>
      blockPolicy.expectedReward blockMDP blockMDP_stochastic () t) hLH).symm
  have hIco0 : ∑ t ∈ Finset.Ico L H,
      blockPolicy.expectedReward blockMDP blockMDP_stochastic () t = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    rw [Finset.mem_Ico] at ht
    exact hlate0 t ht.1 ht.2
  have hearly : ∑ t ∈ Finset.range L,
      blockPolicy.expectedReward blockMDP blockMDP_stochastic () t ≤ (L : ℝ) := by
    calc ∑ t ∈ Finset.range L,
          blockPolicy.expectedReward blockMDP blockMDP_stochastic () t
        ≤ ∑ _t ∈ Finset.range L, (1 : ℝ) :=
          Finset.sum_le_sum fun t _ => (h01 t).2
      _ = (L : ℝ) := by simp
  have htot : ∑ t ∈ Finset.range H,
      blockPolicy.expectedReward blockMDP blockMDP_stochastic () t ≤ (L : ℝ) := by
    rw [hsplit, hIco0, add_zero]
    exact hearly
  have hHposR : (0 : ℝ) < (H : ℝ) := by
    exact Nat.cast_pos.mpr (by omega)
  have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
  have hHcast : (H : ℝ) = ((j + 3 : ℕ) : ℝ) * (L : ℝ) := by
    rw [hHeq]
    push_cast
    ring
  have hj31 : ((j + 2 + 1 : ℕ) : ℝ) = ((j + 3 : ℕ) : ℝ) := by push_cast; ring
  have hscal : (L : ℝ) / (H : ℝ) = 1 / ((j + 2 + 1 : ℕ) : ℝ) := by
    rw [hHcast, hj31]
    have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLposR
    have hj3ne : ((j + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hdiv : (∑ t ∈ Finset.range H,
      blockPolicy.expectedReward blockMDP blockMDP_stochastic () t) / (H : ℝ) ≤
      (L : ℝ) / (H : ℝ) :=
    div_le_div_of_nonneg_right htot (le_of_lt hHposR)
  simp only [meanReward]
  rw [hscal] at hdiv
  push_cast at hdiv ⊢
  exact hdiv

/-- Odd-block endpoint mean is at least `i/(i+1)`, for odd `i` with `2 ≤ i`. -/
theorem blockPolicy_odd_bound (i : ℕ) (hi : Odd i) (h2 : 2 ≤ i) :
    (i : ℝ) / (i + 1 : ℝ) ≤
      meanReward blockMDP blockMDP_stochastic blockPolicy () (blockT i) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
  set L : ℕ := blockT (j + 1) with hLdef
  set H : ℕ := blockT (j + 2) with hHdef
  have hLpos : 0 < L := blockT_succ_pos j
  have hHeq : H = (j + 3) * L := rfl
  have hstep : ∀ n, blockT n ≤ blockT (n + 1) := by
    intro n
    match n with
    | 0 => show blockT 0 ≤ blockT 1; decide
    | 1 => show blockT 1 ≤ blockT 2; decide
    | n + 2 =>
      show blockT (n + 2) ≤ blockT (n + 3)
      have heq : blockT (n + 3) = (n + 4) * blockT (n + 2) := rfl
      rw [heq]
      have h1 : 1 ≤ n + 4 := by omega
      calc blockT (n + 2) = 1 * blockT (n + 2) := by rw [one_mul]
        _ ≤ (n + 4) * blockT (n + 2) := by
          apply Nat.mul_le_mul_right _ h1
  have hmono : Monotone blockT := monotone_nat_of_le_succ hstep
  have hge : ∀ n, n ≤ blockT (n + 1) := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hpos : 0 < blockT (n + 1) := blockT_succ_pos n
      have heq : blockT (n + 2) = (n + 3) * blockT (n + 1) := rfl
      have hle1 : n + 1 ≤ n + 3 := by omega
      have hle2 : n + 3 ≤ (n + 3) * blockT (n + 1) :=
        Nat.le_mul_of_pos_right (n + 3) hpos
      show n + 1 ≤ blockT (n + 2)
      rw [heq]
      exact hle1.trans hle2
  have hjL : j ≤ L := by
    have := hge j
    omega
  have hLH : L ≤ H := by
    rw [hHeq]
    have h1 : 1 ≤ j + 3 := by omega
    calc L = 1 * L := by rw [one_mul]
      _ ≤ (j + 3) * L := Nat.mul_le_mul_right L h1
  have hHITE : ∀ t, L ≤ t → t < H → blockIdx t = j + 2 := by
    intro t hLt hHt
    have hmem : j + 2 < t + 3 := by omega
    have hpred : (fun k => decide (2 ≤ k ∧ t < blockT k)) (j + 2) = true := by
      simp only [decide_eq_true_eq]
      refine ⟨by omega, ?_⟩
      show t < blockT (j + 2)
      omega
    have hbefore : ∀ k, k < j + 2 → (!(fun k => decide (2 ≤ k ∧ t < blockT k)) k) = true := by
      intro k hk
      have hneg : ¬ (2 ≤ k ∧ t < blockT k) := by
        intro hcon
        obtain ⟨hk2, hkt⟩ := hcon
        have hkle : k ≤ j + 1 := by omega
        have hBk : blockT k ≤ L := by
          have := hmono hkle
          omega
        omega
      simp [hneg]
    have hsome : ((List.range (t + 3)).find? (fun k => decide (2 ≤ k ∧ t < blockT k))) = some (j + 2) := by
      rw [List.find?_range_eq_some]
      refine ⟨hpred, List.mem_range.mpr hmem, ?_⟩
      intro k hk
      exact hbefore k hk
    simp only [blockIdx, hsome, Option.getD_some]
  have hact : ∀ (t : ℕ) (x : History Unit Bool t),
      blockPolicy.actionLaw t x = PMF.pure (decide ((blockIdx t) % 2 = 1)) := by
    intro t x
    have heq : blockPolicy.actionLaw t x =
        (if t = 0 then PMF.pure false else PMF.pure (decide ((blockIdx t) % 2 = 1))) := rfl
    rw [heq]
    by_cases ht : t = 0
    · subst ht
      have h0 : blockIdx 0 = 2 := by decide
      rw [h0]
      rfl
    · rw [if_neg ht]
  have hexp : ∀ t, blockPolicy.expectedReward blockMDP blockMDP_stochastic () t =
      (if decide ((blockIdx t) % 2 = 1) then (1 : ℝ) else 0) := by
    intro t
    have htower := HistoryPolicy.sum_law_succ_mul blockMDP blockMDP_stochastic
      blockPolicy () t (fun x a _ => blockMDP.reward (History.last t x) a)
    unfold HistoryPolicy.expectedReward
    rw [htower]
    have hinner : ∀ x : History Unit Bool t,
        (∑ a : Bool, ((blockPolicy.actionLaw t x a).toReal *
          ∑ s : Unit, blockMDP.prob (History.last t x) a s * blockMDP.reward (History.last t x) a)) =
        (if decide ((blockIdx t) % 2 = 1) then (1 : ℝ) else 0) := by
      intro x
      rw [hact t x]
      rw [Fintype.sum_bool]
      by_cases hb : decide ((blockIdx t) % 2 = 1) = true
      · simp only [hb, if_true]
        simp [blockMDP, hb, Fintype.sum_unique]
      · have hbF : decide ((blockIdx t) % 2 = 1) = false := by
          simp [hb]
        simp only [hbF, if_false]
        simp [blockMDP, hbF, Fintype.sum_unique]
    have hsum : ∑ x : History Unit Bool t,
        (HistoryPolicy.law blockMDP blockMDP_stochastic blockPolicy () t x).toReal = 1 :=
      (isRowStochastic_ofPMF (fun _ : Unit =>
        HistoryPolicy.law blockMDP blockMDP_stochastic blockPolicy () t)).2 ()
    calc ∑ x : History Unit Bool t, (HistoryPolicy.law blockMDP blockMDP_stochastic blockPolicy () t x).toReal *
          (∑ a : Bool, ((blockPolicy.actionLaw t x a).toReal *
            ∑ s : Unit, blockMDP.prob (History.last t x) a s * blockMDP.reward (History.last t x) a))
        = ∑ x : History Unit Bool t, (if decide ((blockIdx t) % 2 = 1) then (1 : ℝ) else 0) *
          (HistoryPolicy.law blockMDP blockMDP_stochastic blockPolicy () t x).toReal := by
          apply Finset.sum_congr rfl
          intro x _
          rw [hinner x, mul_comm]
      _ = (if decide ((blockIdx t) % 2 = 1) then (1 : ℝ) else 0) *
          ∑ x : History Unit Bool t, (HistoryPolicy.law blockMDP blockMDP_stochastic blockPolicy () t x).toReal := by
          rw [Finset.mul_sum]
      _ = (if decide ((blockIdx t) % 2 = 1) then (1 : ℝ) else 0) := by
          rw [hsum, mul_one]
  have h01 : ∀ t, 0 ≤ blockPolicy.expectedReward blockMDP blockMDP_stochastic () t := by
    intro t
    rw [hexp t]
    by_cases hb : decide ((blockIdx t) % 2 = 1) = true <;> simp [hb]
  have hlate1 : ∀ t, L ≤ t → t < H →
      blockPolicy.expectedReward blockMDP blockMDP_stochastic () t = 1 := by
    intro t hLt hHt
    rw [hexp t, hHITE t hLt hHt]
    have hmod : (j + 2) % 2 = 1 := Nat.odd_iff.mp hi
    simp [hmod]
  have hsplit : ∑ t ∈ Finset.range H,
        blockPolicy.expectedReward blockMDP blockMDP_stochastic () t =
      ∑ t ∈ Finset.range L,
        blockPolicy.expectedReward blockMDP blockMDP_stochastic () t +
      ∑ t ∈ Finset.Ico L H,
        blockPolicy.expectedReward blockMDP blockMDP_stochastic () t :=
    (Finset.sum_range_add_sum_Ico (fun t =>
      blockPolicy.expectedReward blockMDP blockMDP_stochastic () t) hLH).symm
  have hIco1 : ∑ t ∈ Finset.Ico L H,
      blockPolicy.expectedReward blockMDP blockMDP_stochastic () t = ((H - L : ℕ) : ℝ) := by
    have heq : ∀ t ∈ Finset.Ico L H,
        blockPolicy.expectedReward blockMDP blockMDP_stochastic () t = 1 := by
      intro t ht
      rw [Finset.mem_Ico] at ht
      exact hlate1 t ht.1 ht.2
    rw [Finset.sum_congr rfl heq]
    simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hearlynn : 0 ≤ ∑ t ∈ Finset.range L,
      blockPolicy.expectedReward blockMDP blockMDP_stochastic () t :=
    Finset.sum_nonneg fun t _ => h01 t
  have htot : ((H - L : ℕ) : ℝ) ≤ ∑ t ∈ Finset.range H,
      blockPolicy.expectedReward blockMDP blockMDP_stochastic () t := by
    rw [hsplit, hIco1]
    linarith
  have hHposR : (0 : ℝ) < (H : ℝ) := by
    exact Nat.cast_pos.mpr (by omega)
  have hLposR : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hLpos
  have hHcast : (H : ℝ) = ((j + 3 : ℕ) : ℝ) * (L : ℝ) := by
    rw [hHeq]
    push_cast
    ring
  have hj31 : ((j + 2 + 1 : ℕ) : ℝ) = ((j + 3 : ℕ) : ℝ) := by push_cast; ring
  have hj32 : ((j + 2 : ℕ) : ℝ) = ((j : ℝ)) + 2 := by push_cast; ring
  have hscal : ((H - L : ℕ) : ℝ) / (H : ℝ) =
      ((j + 2 : ℕ) : ℝ) / ((j + 2 + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hLH, hHcast, hj31, hj32]
    have hLne : (L : ℝ) ≠ 0 := ne_of_gt hLposR
    have hj3ne : ((j + 3 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  have hdiv : ((H - L : ℕ) : ℝ) / (H : ℝ) ≤
      (∑ t ∈ Finset.range H,
        blockPolicy.expectedReward blockMDP blockMDP_stochastic () t) / (H : ℝ) :=
    div_le_div_of_nonneg_right htot (le_of_lt hHposR)
  simp only [meanReward]
  rw [hscal] at hdiv
  push_cast at hdiv ⊢
  exact hdiv

/-- The block policy has upper gain 1 and liminf 0. -/
theorem blockPolicy_gains :
    upperGain blockMDP blockMDP_stochastic blockPolicy () = 1 ∧
    liminf (fun N : ℕ => meanReward blockMDP blockMDP_stochastic blockPolicy () N)
      atTop = 0 := by
  set u : ℕ → ℝ := fun N => meanReward blockMDP blockMDP_stochastic blockPolicy () N with hu
  have hact : ∀ (t : ℕ) (x : History Unit Bool t),
      blockPolicy.actionLaw t x = PMF.pure (decide ((blockIdx t) % 2 = 1)) := by
    intro t x
    have heq : blockPolicy.actionLaw t x =
        (if t = 0 then PMF.pure false else PMF.pure (decide ((blockIdx t) % 2 = 1))) := rfl
    rw [heq]
    by_cases ht : t = 0
    · subst ht
      have h0 : blockIdx 0 = 2 := by decide
      rw [h0]
      rfl
    · rw [if_neg ht]
  have hexp : ∀ t, blockPolicy.expectedReward blockMDP blockMDP_stochastic () t =
      (if decide ((blockIdx t) % 2 = 1) then (1 : ℝ) else 0) := by
    intro t
    have htower := HistoryPolicy.sum_law_succ_mul blockMDP blockMDP_stochastic
      blockPolicy () t (fun x a _ => blockMDP.reward (History.last t x) a)
    unfold HistoryPolicy.expectedReward
    rw [htower]
    have hinner : ∀ x : History Unit Bool t,
        (∑ a : Bool, ((blockPolicy.actionLaw t x a).toReal *
          ∑ s : Unit, blockMDP.prob (History.last t x) a s * blockMDP.reward (History.last t x) a)) =
        (if decide ((blockIdx t) % 2 = 1) then (1 : ℝ) else 0) := by
      intro x
      rw [hact t x]
      rw [Fintype.sum_bool]
      by_cases hb : decide ((blockIdx t) % 2 = 1) = true
      · simp only [hb, if_true]
        simp [blockMDP, hb, Fintype.sum_unique]
      · have hbF : decide ((blockIdx t) % 2 = 1) = false := by
          simp [hb]
        simp only [hbF, if_false]
        simp [blockMDP, hbF, Fintype.sum_unique]
    have hsum : ∑ x : History Unit Bool t,
        (HistoryPolicy.law blockMDP blockMDP_stochastic blockPolicy () t x).toReal = 1 :=
      (isRowStochastic_ofPMF (fun _ : Unit =>
        HistoryPolicy.law blockMDP blockMDP_stochastic blockPolicy () t)).2 ()
    calc ∑ x : History Unit Bool t, (HistoryPolicy.law blockMDP blockMDP_stochastic blockPolicy () t x).toReal *
          (∑ a : Bool, ((blockPolicy.actionLaw t x a).toReal *
            ∑ s : Unit, blockMDP.prob (History.last t x) a s * blockMDP.reward (History.last t x) a))
        = ∑ x : History Unit Bool t, (if decide ((blockIdx t) % 2 = 1) then (1 : ℝ) else 0) *
          (HistoryPolicy.law blockMDP blockMDP_stochastic blockPolicy () t x).toReal := by
          apply Finset.sum_congr rfl
          intro x _
          rw [hinner x, mul_comm]
      _ = (if decide ((blockIdx t) % 2 = 1) then (1 : ℝ) else 0) *
          ∑ x : History Unit Bool t, (HistoryPolicy.law blockMDP blockMDP_stochastic blockPolicy () t x).toReal := by
          rw [Finset.mul_sum]
      _ = (if decide ((blockIdx t) % 2 = 1) then (1 : ℝ) else 0) := by
          rw [hsum, mul_one]
  have hE01 : ∀ t, 0 ≤ blockPolicy.expectedReward blockMDP blockMDP_stochastic () t ∧
      blockPolicy.expectedReward blockMDP blockMDP_stochastic () t ≤ 1 := by
    intro t
    rw [hexp t]
    by_cases hb : decide ((blockIdx t) % 2 = 1) = true <;> simp [hb]
  have hu01 : ∀ N, 0 ≤ u N ∧ u N ≤ 1 := by
    intro N
    by_cases hN : N = 0
    · subst hN
      simp only [hu, meanReward, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, div_zero]
      norm_num
    · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
      have hsum_nn : 0 ≤ ∑ t ∈ Finset.range N,
          blockPolicy.expectedReward blockMDP blockMDP_stochastic () t :=
        Finset.sum_nonneg fun t _ => (hE01 t).1
      have hsum_le : ∑ t ∈ Finset.range N,
          blockPolicy.expectedReward blockMDP blockMDP_stochastic () t ≤ (N : ℝ) := by
        calc ∑ t ∈ Finset.range N,
              blockPolicy.expectedReward blockMDP blockMDP_stochastic () t
            ≤ ∑ _t ∈ Finset.range N, (1 : ℝ) :=
              Finset.sum_le_sum fun t _ => (hE01 t).2
          _ = (N : ℝ) := by simp
      simp only [hu, meanReward]
      constructor
      · exact div_nonneg hsum_nn (le_of_lt hNpos)
      · rw [div_le_one hNpos]
        exact hsum_le
  have hrange_sub : Set.range u ⊆ Set.Icc 0 1 := by
    intro x hx
    obtain ⟨N, rfl⟩ := hx
    exact Set.mem_Icc.mpr (hu01 N)
  have hbAbove : BddAbove (Set.range u) :=
    ⟨1, fun x hx => (Set.mem_Icc.mp (hrange_sub hx)).2⟩
  have hbBelow : BddBelow (Set.range u) :=
    ⟨0, fun x hx => (Set.mem_Icc.mp (hrange_sub hx)).1⟩
  have hB_le : Filter.IsBoundedUnder (fun x1 x2 => x1 ≤ x2) Filter.atTop u :=
    hbAbove.isBoundedUnder_of_range
  have hB_ge : Filter.IsBoundedUnder (fun x1 x2 => x2 ≤ x1) Filter.atTop u :=
    hbBelow.isBoundedUnder_of_range
  have hC_le : Filter.IsCoboundedUnder (fun x1 x2 => x1 ≤ x2) Filter.atTop u :=
    hB_ge.isCoboundedUnder_le
  have hC_ge : Filter.IsCoboundedUnder (fun x1 x2 => x2 ≤ x1) Filter.atTop u :=
    hB_le.isCoboundedUnder_ge
  have hstep : ∀ n, blockT n ≤ blockT (n + 1) := by
    intro n
    match n with
    | 0 => show blockT 0 ≤ blockT 1; decide
    | 1 => show blockT 1 ≤ blockT 2; decide
    | n + 2 =>
      show blockT (n + 2) ≤ blockT (n + 3)
      have heq : blockT (n + 3) = (n + 4) * blockT (n + 2) := rfl
      rw [heq]
      have h1 : 1 ≤ n + 4 := by omega
      calc blockT (n + 2) = 1 * blockT (n + 2) := by rw [one_mul]
        _ ≤ (n + 4) * blockT (n + 2) := by
          apply Nat.mul_le_mul_right _ h1
  have hge : ∀ n, n ≤ blockT (n + 1) := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hpos : 0 < blockT (n + 1) := blockT_succ_pos n
      have heq : blockT (n + 2) = (n + 3) * blockT (n + 1) := rfl
      have hle1 : n + 1 ≤ n + 3 := by omega
      have hle2 : n + 3 ≤ (n + 3) * blockT (n + 1) :=
        Nat.le_mul_of_pos_right (n + 3) hpos
      show n + 1 ≤ blockT (n + 2)
      rw [heq]
      exact hle1.trans hle2
  have hv_even_top : Filter.Tendsto (fun k => blockT (2 * k + 2)) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_mono (fun k => show k ≤ blockT (2 * k + 2) from ?_)
    · exact Filter.tendsto_id
    · have h1 : k ≤ 2 * k + 1 := by omega
      have h2 : 2 * k + 1 ≤ blockT (2 * k + 2) := hge (2 * k + 1)
      omega
  have hv_odd_top : Filter.Tendsto (fun k => blockT (2 * k + 3)) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_mono (fun k => show k ≤ blockT (2 * k + 3) from ?_)
    · exact Filter.tendsto_id
    · have h2 : 2 * k + 2 ≤ blockT (2 * k + 3) := hge (2 * k + 2)
      omega
  have hden_even_top : Filter.Tendsto (fun k : ℕ => 2 * k + 2 + 1) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_mono (fun k : ℕ => show k ≤ 2 * k + 2 + 1 from ?_)
    · exact Filter.tendsto_id
    · omega
  have hden_odd_top : Filter.Tendsto (fun k : ℕ => 2 * k + 3 + 1) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_mono (fun k : ℕ => show k ≤ 2 * k + 3 + 1 from ?_)
    · exact Filter.tendsto_id
    · omega
  have hinv_even : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((2 * k + 2 + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hden_even_top
  have hinv_odd : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((2 * k + 3 + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hden_odd_top
  have heven_bound : ∀ k : ℕ, (u ∘ fun k => blockT (2 * k + 2)) k ≤ (1 : ℝ) / ((2 * k + 2 + 1 : ℕ) : ℝ) := by
    intro k
    have hev : Even (2 * k + 2) := ⟨k + 1, by ring⟩
    have hle := blockPolicy_even_bound (2 * k + 2) hev (by omega)
    simpa only [Function.comp_apply, hu, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hle
  have heven_tend : Filter.Tendsto (u ∘ fun k => blockT (2 * k + 2)) Filter.atTop (nhds 0) := by
    apply squeeze_zero (fun k => (hu01 _).1) heven_bound hinv_even
  have hodd_low_tend : Filter.Tendsto (fun k : ℕ => ((2 * k + 3 : ℕ) : ℝ) / ((2 * k + 3 + 1 : ℕ) : ℝ)) Filter.atTop (nhds 1) := by
    have hid : ∀ k : ℕ, ((2 * k + 3 : ℕ) : ℝ) / ((2 * k + 3 + 1 : ℕ) : ℝ) =
        1 - (1 : ℝ) / ((2 * k + 3 + 1 : ℕ) : ℝ) := by
      intro k
      have hne : (((2 * k + 3 + 1 : ℕ)) : ℝ) ≠ 0 := by positivity
      have hcast : (((2 * k + 3 : ℕ)) : ℝ) = (((2 * k + 3 + 1 : ℕ)) : ℝ) - 1 := by
        push_cast
        ring
      rw [hcast]
      field_simp
    simp only [hid]
    have h1 : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) :=
      tendsto_const_nhds
    simpa using h1.sub hinv_odd
  have hodd_tend : Filter.Tendsto (u ∘ fun k => blockT (2 * k + 3)) Filter.atTop (nhds 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hodd_low_tend tendsto_const_nhds
    · filter_upwards with k
      simp only [Function.comp_apply, hu]
      have hod : Odd (2 * k + 3) := ⟨k + 1, by ring⟩
      have hle := blockPolicy_odd_bound (2 * k + 3) hod (by omega)
      push_cast at hle ⊢
      exact hle
    · filter_upwards with k
      simp only [Function.comp_apply, hu]
      exact (hu01 _).2
  have hlimsup_le : limsup u Filter.atTop ≤ 1 := by
    refine Filter.limsup_le_of_le hC_le ?_
    filter_upwards with N
    exact (hu01 N).2
  have hliminf_ge : (0 : ℝ) ≤ liminf u Filter.atTop := by
    refine Filter.le_liminf_of_le hC_ge ?_
    filter_upwards with N
    exact (hu01 N).1
  have hB_le_map_even : Filter.IsBoundedUnder (fun x1 x2 => x1 ≤ x2)
      (Filter.map (fun k => blockT (2 * k + 3)) Filter.atTop) u :=
    hbAbove.isBoundedUnder_of_range
  have hB_ge_map_even : Filter.IsBoundedUnder (fun x1 x2 => x2 ≤ x1)
      (Filter.map (fun k => blockT (2 * k + 3)) Filter.atTop) u :=
    hbBelow.isBoundedUnder_of_range
  have hB_le_map_odd : Filter.IsBoundedUnder (fun x1 x2 => x1 ≤ x2)
      (Filter.map (fun k => blockT (2 * k + 2)) Filter.atTop) u :=
    hbAbove.isBoundedUnder_of_range
  have hB_ge_map_odd : Filter.IsBoundedUnder (fun x1 x2 => x2 ≤ x1)
      (Filter.map (fun k => blockT (2 * k + 2)) Filter.atTop) u :=
    hbBelow.isBoundedUnder_of_range
  have hC_le_map_even : Filter.IsCoboundedUnder (fun x1 x2 => x1 ≤ x2)
      (Filter.map (fun k => blockT (2 * k + 3)) Filter.atTop) u :=
    hB_ge_map_even.isCoboundedUnder_le
  have hC_ge_map_even : Filter.IsCoboundedUnder (fun x1 x2 => x2 ≤ x1)
      (Filter.map (fun k => blockT (2 * k + 3)) Filter.atTop) u :=
    hB_le_map_even.isCoboundedUnder_ge
  have hC_le_map_odd : Filter.IsCoboundedUnder (fun x1 x2 => x1 ≤ x2)
      (Filter.map (fun k => blockT (2 * k + 2)) Filter.atTop) u :=
    hB_ge_map_odd.isCoboundedUnder_le
  have hC_ge_map_odd : Filter.IsCoboundedUnder (fun x1 x2 => x2 ≤ x1)
      (Filter.map (fun k => blockT (2 * k + 2)) Filter.atTop) u :=
    hB_le_map_odd.isCoboundedUnder_ge
  have hsup_odd : limsup (u ∘ fun k => blockT (2 * k + 3)) Filter.atTop = 1 :=
    Filter.Tendsto.limsup_eq hodd_tend
  have hinf_even : liminf (u ∘ fun k => blockT (2 * k + 2)) Filter.atTop = 0 :=
    Filter.Tendsto.liminf_eq heven_tend
  have hcomp_sup : limsup (u ∘ fun k => blockT (2 * k + 3)) Filter.atTop ≤ limsup u Filter.atTop :=
    Filter.Tendsto.limsup_comp_le_limsup hv_odd_top hC_le_map_even hB_le
  have hcomp_inf : liminf u Filter.atTop ≤ liminf (u ∘ fun k => blockT (2 * k + 2)) Filter.atTop :=
    Filter.Tendsto.liminf_le_liminf_comp hv_even_top hC_ge_map_odd hB_ge
  have hgain1 : upperGain blockMDP blockMDP_stochastic blockPolicy () = 1 := by
    simp only [upperGain, hu]
    apply le_antisymm hlimsup_le
    rw [← hsup_odd]
    exact hcomp_sup
  have hgain0 : liminf u Filter.atTop = 0 :=
    le_antisymm (by rw [hinf_even] at hcomp_inf; exact hcomp_inf) hliminf_ge
  exact ⟨hgain1, hgain0⟩

/-- Always-`false` stationary history policy, concrete in the state type. -/
noncomputable def alwaysFalseReward {S : Type} :
    HistoryPolicy (fun _ : S => (Set.univ : Set Bool)) where
  actionLaw _ _ := PMF.pure false
  available_mass _ _ _ ha := (ha (Set.mem_univ _)).elim

/-- Zero horizon mean is zero. -/
theorem blockMDP_zero_horizon :
    meanReward blockMDP blockMDP_stochastic (alwaysFalseReward (S := Unit)) () 0 = 0 := by
  have hrange : Finset.range 0 = (∅ : Finset ℕ) := rfl
  simp [meanReward]

/-- Positive horizon distinguishes the strictly inferior action. -/
theorem blockMDP_positive_horizon :
    meanReward blockMDP blockMDP_stochastic (alwaysFalseReward (S := Unit)) () 4 = 0 ∧
    meanReward blockMDP blockMDP_stochastic
      (HistoryPolicy.ofStationary (fun _ : Unit => true)) () 4 = 1 := by
  have hF : ∀ t, (alwaysFalseReward (S := Unit)).expectedReward blockMDP blockMDP_stochastic () t = 0 := by
    intro t
    have htower := HistoryPolicy.sum_law_succ_mul blockMDP blockMDP_stochastic (alwaysFalseReward (S := Unit)) () t (fun x a _ => blockMDP.reward (History.last t x) a)
    unfold HistoryPolicy.expectedReward
    rw [htower]
    have hinner : ∀ x : History Unit Bool t, (∑ a : Bool, ((alwaysFalseReward (S := Unit)).actionLaw t x a).toReal * ∑ s : Unit, blockMDP.prob (History.last t x) a s * blockMDP.reward (History.last t x) a) = 0 := by
      intro x
      rw [Fintype.sum_bool]
      simp [alwaysFalseReward, blockMDP]
    simp only [hinner, mul_zero, Finset.sum_const_zero]
  have hT : ∀ t, (HistoryPolicy.ofStationary (fun _ : Unit => true)).expectedReward blockMDP blockMDP_stochastic () t = 1 := by
    intro t
    have htower := HistoryPolicy.sum_law_succ_mul blockMDP blockMDP_stochastic (HistoryPolicy.ofStationary (fun _ : Unit => true)) () t (fun x a _ => blockMDP.reward (History.last t x) a)
    unfold HistoryPolicy.expectedReward
    rw [htower]
    have hinner : ∀ x : History Unit Bool t, (∑ a : Bool, ((HistoryPolicy.ofStationary (fun _ : Unit => true)).actionLaw t x a).toReal * ∑ s : Unit, blockMDP.prob (History.last t x) a s * blockMDP.reward (History.last t x) a) = 1 := by
      intro x
      simp only [HistoryPolicy.ofStationary_actionLaw]
      rw [Fintype.sum_bool]
      simp [blockMDP]
    have hsum : ∑ x : History Unit Bool t, (HistoryPolicy.law blockMDP blockMDP_stochastic (HistoryPolicy.ofStationary (fun _ : Unit => true)) () t x).toReal = 1 := (isRowStochastic_ofPMF (fun _ : Unit => HistoryPolicy.law blockMDP blockMDP_stochastic (HistoryPolicy.ofStationary (fun _ : Unit => true)) () t)).2 ()
    simp only [hinner, mul_one]
    exact hsum
  constructor
  · simp only [meanReward, Finset.sum_range_succ, hF]
    norm_num
  · simp only [meanReward, Finset.sum_range_succ, hT]
    norm_num

/-- Concrete Bellman equation at multiplier one for the one-state fixture. -/
theorem blockMDP_isACOE : IsACOE blockMDP 1 (fun _ => 0) := by
  have hq0 : qValue blockMDP 1 (fun _ => (0 : ℝ)) () false = 0 := by
    simp [qValue, blockMDP]
  have hq1 : qValue blockMDP 1 (fun _ => (0 : ℝ)) () true = 1 := by
    simp [qValue, blockMDP]
  intro s
  cases s
  have hle : ∀ a ∈ (Finset.univ : Finset Bool), qValue blockMDP 1 (fun _ => (0 : ℝ)) () a ≤ 1 := by
    intro a ha
    cases a
    · rw [hq0]
      exact zero_le_one
    · rw [hq1]
  have hsup : bellman blockMDP 1 (fun _ => (0 : ℝ)) () = 1 := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro a ha
      exact hle a ha
    · have hmem : true ∈ (Finset.univ : Finset Bool) := Finset.mem_univ true
      have hle' := Finset.le_sup' (qValue blockMDP 1 (fun _ => (0 : ℝ)) ()) hmem
      rw [hq1] at hle'
      exact hle'
  show (1 : ℝ) + (fun _ => (0 : ℝ)) () = bellman blockMDP 1 (fun _ => (0 : ℝ)) ()
  rw [hsup]
  norm_num

/-- The same greedy convergence as a real client of `average_reward_verification`:
applies the main theorem after verifying the concrete Bellman equation. -/
theorem blockMDP_greedy_limit_via_verification :
    Tendsto (fun N : ℕ => meanReward blockMDP blockMDP_stochastic
      (HistoryPolicy.ofStationary (greedy blockMDP 1 (fun _ => 0))) () N)
      atTop (𝓝 1) := by
  have hsol : IsACOE blockMDP 1 (fun _ => 0) := blockMDP_isACOE
  have hver := average_reward_verification blockMDP_stochastic hsol
  have hconv := hver.2.1 ()
  simpa using hconv

/-- General randomized policy: fair uniform first action, then repeats the previous action; its mean reward on `blockMDP` is `1 / 2` at every positive horizon. -/
noncomputable def randRepeatPolicy {S : Type} :
    HistoryPolicy (fun _ : S => (Set.univ : Set Bool)) where
  actionLaw
    | 0, _ => PMF.uniformFintype Bool
    | _ + 1, x => PMF.pure x.2.1
  available_mass _ _ _ ha := (ha (Set.mem_univ _)).elim

/-- One-step conditional action law: for an arbitrary history, a previous action of `true` is repeated with probability one; earliest and previous actions agree on reachable histories of this policy, not on arbitrary ones. -/
theorem randRepeatPolicy_repeat_after_true (n : ℕ)
    (h : History Unit Bool (n + 1)) (hprev : h.2.1 = true) :
    randRepeatPolicy.actionLaw (n + 1) h = PMF.pure true := by
  simp [randRepeatPolicy, hprev]

/-- Finite-horizon mean of the randomized policy is `1 / 2` (positive horizon). -/
theorem randRepeatPolicy_mean (N : ℕ) (hN : 0 < N) :
    meanReward blockMDP blockMDP_stochastic randRepeatPolicy () N = 1 / 2 := by
  have hunif : ∀ a : Bool, (PMF.uniformFintype Bool a).toReal = 1 / 2 := by
    intro a
    cases a <;> simp [PMF.uniformFintype_apply, Fintype.card_bool] <;> norm_num
  have hE0 : randRepeatPolicy.expectedReward blockMDP blockMDP_stochastic () 0 = 1 / 2 := by
    have htower := HistoryPolicy.sum_law_succ_mul blockMDP blockMDP_stochastic (randRepeatPolicy (S := Unit)) () 0 (fun x a _ => blockMDP.reward (History.last 0 x) a)
    unfold HistoryPolicy.expectedReward
    rw [htower]
    have hinner : ∀ x : History Unit Bool 0, (∑ a : Bool, ((randRepeatPolicy (S := Unit)).actionLaw 0 x a).toReal * ∑ s : Unit, blockMDP.prob (History.last 0 x) a s * blockMDP.reward (History.last 0 x) a) = 1 / 2 := by
      intro x
      have hU : ∀ a : Bool, ((randRepeatPolicy (S := Unit)).actionLaw 0 x a).toReal = 1 / 2 := by
        intro a
        show (PMF.uniformFintype Bool a).toReal = 1 / 2
        exact hunif a
      rw [Fintype.sum_bool]
      simp only [hU, blockMDP, History.last]
      simp only [Fintype.sum_unique]
      norm_num
    have hsum : ∑ x : History Unit Bool 0, (HistoryPolicy.law blockMDP blockMDP_stochastic (randRepeatPolicy (S := Unit)) () 0 x).toReal = 1 := (isRowStochastic_ofPMF (fun _ : Unit => HistoryPolicy.law blockMDP blockMDP_stochastic (randRepeatPolicy (S := Unit)) () 0)).2 ()
    simp only [hinner]
    rw [← Finset.sum_mul, hsum, one_mul]
  have hsucc : ∀ t, randRepeatPolicy.expectedReward blockMDP blockMDP_stochastic () (t + 1) = randRepeatPolicy.expectedReward blockMDP blockMDP_stochastic () t := by
    intro t
    have htower := HistoryPolicy.sum_law_succ_mul blockMDP blockMDP_stochastic (randRepeatPolicy (S := Unit)) () (t + 1) (fun x a _ => blockMDP.reward (History.last (t + 1) x) a)
    unfold HistoryPolicy.expectedReward at htower ⊢
    rw [htower]
    have hinner : ∀ x : History Unit Bool (t + 1), (∑ a : Bool, (((randRepeatPolicy (S := Unit)).actionLaw (t + 1) x a).toReal * ∑ s : Unit, blockMDP.prob (History.last (t + 1) x) a s * blockMDP.reward (History.last (t + 1) x) a)) = blockMDP.reward () x.2.1 := by
      intro x
      have hact : (randRepeatPolicy (S := Unit)).actionLaw (t + 1) x = PMF.pure x.2.1 := rfl
      rw [hact, Fintype.sum_bool]
      cases h : x.2.1 <;> simp [h, blockMDP, History.last, Fintype.sum_unique]
    simp only [hinner]
  have hall : ∀ t, randRepeatPolicy.expectedReward blockMDP blockMDP_stochastic () t = 1 / 2 := by
    intro t
    induction t with
    | zero => exact hE0
    | succ t ih => rw [hsucc t, ih]
  have hcsum : ∑ t ∈ Finset.range N, randRepeatPolicy.expectedReward blockMDP blockMDP_stochastic () t = N * (1 / 2 : ℝ) := by
    simp only [hall, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hNne : ((N : ℝ)) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (ne_of_gt hN)
  simp only [meanReward, hcsum]
  field_simp

/-- Two states, uniform transitions, nonconstant rewards. -/
noncomputable def twoStateReward : MDP Bool Bool ℝ where
  reward s a := (if s then 2 else 0) + (if a then 1 else 0)
  prob _ _ _ := 1 / 2

theorem twoStateReward_stochastic : twoStateReward.Stochastic :=
  ⟨fun _ _ _ => by norm_num [twoStateReward], fun _ _ => by norm_num [twoStateReward]⟩

/-- Action `false` is strictly inferior to `true` at every state. -/
theorem twoStateReward_inferior (s : Bool) :
    twoStateReward.reward s false < twoStateReward.reward s true := by
  have hrew : ∀ b : Bool, twoStateReward.reward s b = (if s then (2 : ℝ) else 0) + (if b then 1 else 0) := fun b => rfl
  cases s <;> norm_num [twoStateReward]

/-- From `false` under always-`false`, the mean is zero at horizon 0 and strictly positive at horizon 3. -/
theorem twoStateReward_horizons :
    meanReward twoStateReward twoStateReward_stochastic
        (alwaysFalseReward (S := Bool)) false 0 = 0 ∧
    0 < meanReward twoStateReward twoStateReward_stochastic
        (alwaysFalseReward (S := Bool)) false 3 := by
  have hnonneg : ∀ t, 0 ≤ (alwaysFalseReward (S := Bool)).expectedReward twoStateReward twoStateReward_stochastic false t := by
    intro t
    unfold HistoryPolicy.expectedReward
    apply Finset.sum_nonneg
    intro p _
    apply mul_nonneg
    · exact ENNReal.toReal_nonneg
    · cases (History.last t p.1) <;> cases p.2.1 <;> simp [twoStateReward] <;> norm_num
  have hE1pos : 0 < (alwaysFalseReward (S := Bool)).expectedReward twoStateReward twoStateReward_stochastic false 1 := by
    unfold HistoryPolicy.expectedReward
    let pstar : History Bool Bool 1 × (Bool × Bool) := ((false, (false, true)), (false, true))
    have hmass : (HistoryPolicy.law twoStateReward twoStateReward_stochastic (alwaysFalseReward (S := Bool)) false 2 pstar).toReal = 1 / 4 := by
      have e1 := HistoryPolicy.law_toReal_apply_succ twoStateReward twoStateReward_stochastic (alwaysFalseReward (S := Bool)) false 1 (false, (false, true)) false true
      have e0 := HistoryPolicy.law_toReal_apply_succ twoStateReward twoStateReward_stochastic (alwaysFalseReward (S := Bool)) false 0 false false true
      have hact0 : ((alwaysFalseReward (S := Bool)).actionLaw 0 false false).toReal = 1 := by
        simp [alwaysFalseReward]
      have hact1 : ((alwaysFalseReward (S := Bool)).actionLaw 1 (false, (false, true)) false).toReal = 1 := by
        simp [alwaysFalseReward]
      have hprob0 : twoStateReward.prob false false true = 1 / 2 := rfl
      have hprob1 : twoStateReward.prob true false true = 1 / 2 := rfl
      have h0 : (HistoryPolicy.law twoStateReward twoStateReward_stochastic (alwaysFalseReward (S := Bool)) false 0 false).toReal = 1 := by
        rw [HistoryPolicy.law_toReal_apply]
        simp [HistoryPolicy.weight, History.origin, HistoryPolicy.factors, List.prod_nil]
      have hstar : pstar = ((false, (false, true)), false, true) := rfl
      rw [hstar, e1, e0, h0, hact0, hact1]
      simp only [History.last]
      rw [hprob0, hprob1]
      norm_num
    have hrew : twoStateReward.reward (History.last 1 pstar.1) pstar.2.1 = 2 := by
      simp [pstar, twoStateReward, History.last]
    have hterm : (HistoryPolicy.law twoStateReward twoStateReward_stochastic (alwaysFalseReward (S := Bool)) false 2 pstar).toReal * twoStateReward.reward (History.last 1 pstar.1) pstar.2.1 = 1 / 2 := by
      rw [hmass, hrew]
      norm_num
    have hnn : ∀ p ∈ (Finset.univ : Finset (History Bool Bool 1 × (Bool × Bool))), 0 ≤ (HistoryPolicy.law twoStateReward twoStateReward_stochastic (alwaysFalseReward (S := Bool)) false 2 p).toReal * twoStateReward.reward (History.last 1 p.1) p.2.1 := by
      intro p _
      apply mul_nonneg ENNReal.toReal_nonneg
      cases (History.last 1 p.1) <;> cases p.2.1 <;> simp [twoStateReward] <;> norm_num
    have hle2 := Finset.single_le_sum hnn (Finset.mem_univ pstar)
    rw [hterm] at hle2
    linarith
  constructor
  · simp only [meanReward, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_div]
  · have hle : (alwaysFalseReward (S := Bool)).expectedReward twoStateReward twoStateReward_stochastic false 1 ≤ ∑ t ∈ Finset.range 3, (alwaysFalseReward (S := Bool)).expectedReward twoStateReward twoStateReward_stochastic false t := by
      apply Finset.single_le_sum (fun t _ => hnonneg t)
      norm_num
    have hsumpos : 0 < ∑ t ∈ Finset.range 3, (alwaysFalseReward (S := Bool)).expectedReward twoStateReward twoStateReward_stochastic false t := lt_of_lt_of_le hE1pos hle
    rw [meanReward]
    have hN : (0 : ℝ) < ((3 : ℕ) : ℝ) := by norm_num
    exact div_pos hsumpos hN

end AverageRewardTests

end Cslib.Algorithms.Lean.MarkovDecision
