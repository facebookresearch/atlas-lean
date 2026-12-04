/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SingleMinded
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Blocker thresholds for score-ranked single-minded bidders

A bidder with request of size `k ≥ 1` and bid `b ≥ 0` has score `b / √k`. Fix finitely many
rivals `R` with scores `s j` and say, for each rival, whether the bidder comes `before` it in
the fixed priority. The bidder beats a rival if its score is strictly higher, or equal and
it comes first. This file computes the critical bid of the rule "win iff every rival in `R`
is beaten": the largest rival score (`0` if there is none) times `√k`. A bid strictly above
that price wins, a bid strictly below loses, and at equality the fixed priority decides.

In the Lehmann–O'Callaghan–Shoham greedy auction, `R` is the list of requests that intersect
the bidder's request and are accepted by the greedy run with the bidder removed.

## Main results

* `sInf_thresholdSet`: the critical bid is `blockerScore s R * √k`.
* `mem_thresholdSet_of_price_lt`, `notMem_thresholdSet_of_lt_price`: strict comparisons decide.
* `price_mem_thresholdSet_iff`: at the price, the bidder wins iff it comes before every rival
  whose score equals the largest one.
-/

namespace Cslib.GameTheory.SingleMinded

open Set

variable {ι : Type*}

/-- Own score `x` beats rival `j`: a strictly higher score, or the same score and first in the
fixed priority. -/
def Beats (s : ι → ℝ) (before : ι → Prop) (x : ℝ) (j : ι) : Prop :=
  s j < x ∨ (s j = x ∧ before j)

/-- The largest rival score, or `0` when there is no rival. -/
noncomputable def blockerScore (s : ι → ℝ) (R : List ι) : ℝ := (R.map s).foldr max 0

/-- The nonnegative bids for a request of size `k` that beat every rival in `R`. -/
noncomputable def thresholdSet (s : ι → ℝ) (before : ι → Prop) (R : List ι) (k : ℕ) :
    Set ℝ :=
  {b | 0 ≤ b ∧ ∀ j ∈ R, Beats s before (b / √(k : ℝ)) j}

variable {s : ι → ℝ} {before : ι → Prop} {R R' : List ι} {k : ℕ} {x x' b : ℝ}

theorem blockerScore_nil (s : ι → ℝ) : blockerScore s [] = 0 := rfl

theorem blockerScore_cons (s : ι → ℝ) (j : ι) (R : List ι) :
    blockerScore s (j :: R) = max (s j) (blockerScore s R) := rfl

theorem blockerScore_nonneg (s : ι → ℝ) (R : List ι) : 0 ≤ blockerScore s R := by
  induction R with
  | nil => exact le_rfl
  | cons j R ih => rw [blockerScore_cons]; exact ih.trans (le_max_right _ _)

theorem le_blockerScore {j : ι} (hj : j ∈ R) : s j ≤ blockerScore s R := by
  induction R with
  | nil => simp at hj
  | cons i R ih =>
    rw [blockerScore_cons]
    rcases List.mem_cons.mp hj with rfl | hj
    · exact le_max_left _ _
    · exact (ih hj).trans (le_max_right _ _)

theorem blockerScore_le (hx : 0 ≤ x) (h : ∀ j ∈ R, s j ≤ x) : blockerScore s R ≤ x := by
  induction R with
  | nil => exact hx
  | cons i R ih =>
    rw [blockerScore_cons]
    exact max_le (h i List.mem_cons_self) (ih fun j hj ↦ h j (List.mem_cons_of_mem i hj))

/-- A nonnegative score below the largest rival score is below some rival's score. -/
theorem exists_lt_of_lt_blockerScore (hx : 0 ≤ x) (h : x < blockerScore s R) :
    ∃ j ∈ R, x < s j := by
  by_contra hn
  push Not at hn
  exact (blockerScore_le hx hn).not_gt h

/-- When some rival exists, the largest score is attained. -/
theorem exists_eq_blockerScore (hR : R ≠ []) (hs : ∀ j ∈ R, 0 ≤ s j) :
    ∃ j ∈ R, s j = blockerScore s R := by
  induction R with
  | nil => exact absurd rfl hR
  | cons i R ih =>
    rw [blockerScore_cons]
    by_cases hRn : R = []
    · subst hRn
      exact ⟨i, List.mem_cons_self, (max_eq_left (hs i List.mem_cons_self)).symm⟩
    obtain ⟨j, hj, hjeq⟩ := ih hRn fun j hj ↦ hs j (List.mem_cons_of_mem i hj)
    rcases le_total (s i) (blockerScore s R) with hle | hle
    · exact ⟨j, List.mem_cons_of_mem i hj, by rw [max_eq_right hle, hjeq]⟩
    · exact ⟨i, List.mem_cons_self, (max_eq_left hle).symm⟩

theorem blockerScore_mono (hsub : R' ⊆ R) : blockerScore s R' ≤ blockerScore s R :=
  blockerScore_le (blockerScore_nonneg s R) fun _ hj ↦ le_blockerScore (hsub hj)

theorem Beats.le {j : ι} (h : Beats s before x j) : s j ≤ x := by
  rcases h with h | h
  · exact h.le
  · exact h.1.le

theorem Beats.mono {j : ι} (h : Beats s before x j) (hxx' : x ≤ x') : Beats s before x' j := by
  rcases h with h | h
  · exact Or.inl (h.trans_le hxx')
  · rcases hxx'.lt_or_eq with hlt | heq
    · exact Or.inl (h.1 ▸ hlt)
    · exact Or.inr ⟨h.1.trans heq, h.2⟩

theorem beats_of_lt {j : ι} (h : s j < x) : Beats s before x j := Or.inl h

/-- The critical bid of a request of size `k`. -/
noncomputable def price (s : ι → ℝ) (R : List ι) (k : ℕ) : ℝ := blockerScore s R * √(k : ℝ)

theorem price_nonneg (s : ι → ℝ) (R : List ι) (k : ℕ) : 0 ≤ price s R k :=
  mul_nonneg (blockerScore_nonneg s R) (Real.sqrt_nonneg _)

private theorem sqrt_pos (hk : 0 < k) : 0 < √(k : ℝ) :=
  Real.sqrt_pos.mpr (by exact_mod_cast hk)

theorem lt_price_iff (hk : 0 < k) : b < price s R k ↔ b / √(k : ℝ) < blockerScore s R :=
  (div_lt_iff₀ (sqrt_pos hk)).symm

theorem le_div_sqrt_iff (hk : 0 < k) : x ≤ b / √(k : ℝ) ↔ x * √(k : ℝ) ≤ b :=
  le_div_iff₀ (sqrt_pos hk)

theorem lt_div_sqrt_iff (hk : 0 < k) : x < b / √(k : ℝ) ↔ x * √(k : ℝ) < b :=
  lt_div_iff₀ (sqrt_pos hk)

/-- Every winning bid is at least the price. -/
theorem price_le_of_mem (hk : 0 < k) (hb : b ∈ thresholdSet s before R k) : price s R k ≤ b := by
  rw [price, ← le_div_sqrt_iff hk]
  exact blockerScore_le (div_nonneg hb.1 (Real.sqrt_nonneg _)) fun j hj ↦ (hb.2 j hj).le

/-- A bid strictly above the price wins. -/
theorem mem_thresholdSet_of_price_lt (hk : 0 < k) (hb : price s R k < b) :
    b ∈ thresholdSet s before R k := by
  refine ⟨(price_nonneg s R k).trans hb.le, fun j hj ↦ beats_of_lt ?_⟩
  rw [price, ← lt_div_sqrt_iff hk] at hb
  exact (le_blockerScore hj).trans_lt hb

/-- A bid strictly below the price loses. -/
theorem notMem_thresholdSet_of_lt_price (hk : 0 < k) (hb : b < price s R k) :
    b ∉ thresholdSet s before R k :=
  fun hm ↦ (price_le_of_mem hk hm).not_gt hb

/-- **Critical bid.** The infimum of the winning bids is the largest rival score times `√k`. -/
theorem sInf_thresholdSet (hk : 0 < k) :
    sInf (thresholdSet s before R k) = price s R k := by
  have hne : (thresholdSet s before R k).Nonempty :=
    ⟨price s R k + 1, mem_thresholdSet_of_price_lt hk (lt_add_one _)⟩
  apply le_antisymm
  · calc sInf (thresholdSet s before R k) ≤ sInf (Ioi (price s R k)) :=
          csInf_le_csInf ⟨0, fun _ hb ↦ hb.1⟩ nonempty_Ioi
            fun _ hb ↦ mem_thresholdSet_of_price_lt hk hb
      _ = price s R k := csInf_Ioi
  · exact le_csInf hne fun _ hb ↦ price_le_of_mem hk hb

/-- **Equality.** At the price, the bidder wins iff it comes before every rival whose score is
the largest one. -/
theorem price_mem_thresholdSet_iff (hk : 0 < k) :
    price s R k ∈ thresholdSet s before R k ↔
      ∀ j ∈ R, s j = blockerScore s R → before j := by
  have hx : price s R k / √(k : ℝ) = blockerScore s R := by
    rw [price, mul_div_assoc, div_self (sqrt_pos hk).ne', mul_one]
  simp only [thresholdSet, mem_ofPred_eq, hx, price_nonneg, true_and, Beats]
  refine ⟨fun h j hj heq ↦ ?_, fun h j hj ↦ ?_⟩
  · rcases h j hj with h | h
    · exact absurd heq h.ne
    · exact h.2
  · rcases (le_blockerScore (s := s) hj).lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, h j hj heq⟩

end Cslib.GameTheory.SingleMinded
