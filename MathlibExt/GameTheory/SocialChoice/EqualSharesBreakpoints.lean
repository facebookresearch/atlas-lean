/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MethodOfEqualShares
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-! # Finite breakpoint calculation for Equal Shares

A price is found by comparing the capped sum with one and solving an affine
equation. The breakpoints are the supporters' current balances and zero.

Source: Peters and Skowron, <https://arxiv.org/abs/1911.11747v3>, §2.2, Eq. (1).
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.ApprovalCommittee

open scoped BigOperators

variable {V C : Type*} [Fintype V] [DecidableEq C]

/-- The finite price breakpoints: zero and the balances of supporters of `c`.

Derived here from the breakpoints of the individual capped payments.

Source: Peters and Skowron, <https://arxiv.org/abs/1911.11747v3>, §2.2, Eq. (1). -/
noncomputable def mesBreakpoints (A : V → Finset C) (b : V → ℝ) (c : C) : Finset ℝ :=
  haveI := Classical.decEq ℝ
  insert 0 ((Finset.univ.filter (fun i => c ∈ A i)).image b)

/-- At most one breakpoint per voter, plus zero. Repeated balances can only
reduce the count.

Derived here from the finite image bound.

Source: Peters and Skowron, <https://arxiv.org/abs/1911.11747v3>, §2.2. -/
theorem mesBreakpoints_card_le (A : V → Finset C) (b : V → ℝ) (c : C) :
    (mesBreakpoints A b c).card ≤ Fintype.card V + 1 := by
  classical
  unfold mesBreakpoints
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    (Finset.card_image_le.trans (Finset.card_filter_le _ _)) 1) |>.trans (by simp)

/-- The price of a fundable candidate is obtained from a breakpoint `t`.
Subtract the balances at or below `t` from one and divide by the number of
supporters above `t`. For the witness `t` this number is positive. Thus one
can enumerate at most `n+1` trial breakpoints, reject invalid prices, and
choose the smallest exact cap. No oracle for real optimization is required
on rational input.

Derived here by taking the last breakpoint strictly below the least cap.

Source: Peters and Skowron, <https://arxiv.org/abs/1911.11747v3>, §2.2, Eq. (1). -/
theorem IsMESPrice.exists_breakpoint {A : V → Finset C} {b : V → ℝ} {c : C} {ρ : ℝ}
    (h : IsMESPrice A b c ρ) (hb : ∀ i, 0 ≤ b i) :
    ∃ t ∈ mesBreakpoints A b c, t < ρ ∧
      (Finset.univ.filter (fun i => c ∈ A i ∧ t < b i)).Nonempty ∧
      ρ = (1 - ∑ i ∈ Finset.univ.filter (fun i => c ∈ A i ∧ b i ≤ t), b i) /
        (Finset.univ.filter (fun i => c ∈ A i ∧ t < b i)).card := by
  classical
  have hρ : 0 < ρ := by
    refine lt_of_le_of_ne h.1.1 (fun h0 => ?_)
    have hs := h.1.2
    rw [← h0] at hs
    simp only [min_eq_right (hb _), ite_self, Finset.sum_const_zero] at hs
    exact zero_ne_one hs
  let B := (mesBreakpoints A b c).filter (· < ρ)
  have hz : 0 ∈ B := Finset.mem_filter.mpr ⟨by simp [mesBreakpoints], hρ⟩
  obtain ⟨t, ht, hmax⟩ := Finset.exists_max_image B id ⟨0, hz⟩
  have ht0 : 0 ≤ t := hmax 0 hz
  have htr := (Finset.mem_filter.mp ht).2
  have hbt (i : V) (hi : c ∈ A i) (hbi : b i < ρ) : b i ≤ t := by
    apply hmax
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (by simp [hi])), hbi⟩
  let U := Finset.univ.filter (fun i => c ∈ A i ∧ t < b i)
  let L := Finset.univ.filter (fun i => c ∈ A i ∧ b i ≤ t)
  have hU : U.Nonempty := by
    by_contra hE
    have hh (i : V) (hi : c ∈ A i) : b i ≤ t := by
      by_contra! hn
      exact hE ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hn⟩⟩
    have heq : (∑ i, if c ∈ A i then min (b i) t else 0) = 1 := by
      have he := h.1.2
      apply Eq.trans _ he
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : c ∈ A i
      · simp only [hi, ite_true, min_eq_left (hh i hi), min_eq_left ((hh i hi).trans htr.le)]
      · simp [hi]
    exact htr.not_ge (h.2 ⟨ht0, heq⟩)
  have heq (i : V) : (if c ∈ A i then min (b i) ρ else 0) =
      (if c ∈ A i ∧ b i ≤ t then b i else 0) + (if c ∈ A i ∧ t < b i then ρ else 0) := by
    by_cases hi : c ∈ A i
    · rcases le_or_gt (b i) t with ht' | ht'
      · simp [hi, ht', not_lt_of_ge ht', min_eq_left (ht'.trans htr.le)]
      · have hp : ρ ≤ b i := le_of_not_gt fun hn => ht'.not_ge (hbt i hi hn)
        simp [hi, ht', not_le_of_gt ht', min_eq_right hp]
    · simp [hi]
  have hsum := h.1.2
  simp_rw [heq, Finset.sum_add_distrib, ← Finset.sum_filter] at hsum
  have hsum' : (∑ i ∈ L, b i) + (U.card : ℝ) * ρ = 1 := by
    simpa only [Finset.sum_const, nsmul_eq_mul, L, U] using hsum
  refine ⟨t, (Finset.mem_filter.mp ht).1, htr, hU, ?_⟩
  have hpos : 0 < (U.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hU
  apply (eq_div_iff hpos.ne').mpr
  linarith only [hsum', mul_comm ρ (U.card : ℝ)]

end MathlibExt.GameTheory.SocialChoice.ApprovalCommittee
