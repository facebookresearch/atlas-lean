/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.FiniteBernoulliFactoryEnvelopes
import Mathlib.Tactic

/-!
# Two inspections at one and three flips

Pointwise ordering of the acceptance polynomials is weaker than compatibility of their
integer layer counts. A separate realizable example leaves two ordered words undecided.
-/

namespace MathlibExtTest.FiniteBernoulliFactoryEnvelopes

open ProbabilityTheory ProbabilityTheory.CoinEnvelopes MeasureTheory Finset
open scoped unitInterval

private def d (i : ℕ) := if i = 0 then 1 else 3
private lemma mono_d : Monotone d := by intro i j h; unfold d; split_ifs <;> omega
private def A₁ : ℕ → ℕ := fun k ↦ if k = 1 then 1 else 0
private def bad : ℕ → ℕ := fun k ↦ if k = 0 then 1 else if k = 2 then 3 else if k = 3 then 1 else 0

-- At every bias the later lower envelope dominates the earlier one, but the old accepted
-- word H forces HTT to be accepted; the new table asks for zero at one head.
example : (∀ p : unitInterval, mass 1 A₁ p ≤ mass 3 bad p) ∧
    ¬ ∃ T : (i : ℕ) → Decision (d i),
      (∀ i ≤ 1, ∀ k, count (d i) (T i).yes k = (if i = 0 then A₁ k else bad k) ∧
        count (d i) (T i).no k = 0) ∧ ∀ i < 1, Extends (T i) (T (i + 1)) := by
  constructor
  · intro p; let q := 1 - (p : ℝ)
    have positive : 0 ≤ q * (((p : ℝ) - q) ^ 2 + (p : ℝ) * q) :=
      mul_nonneg (sub_nonneg.mpr p.property.2)
        (add_nonneg (sq_nonneg _) (mul_nonneg p.property.1 (sub_nonneg.mpr p.property.2)))
    dsimp [q] at positive; norm_num [mass, A₁, bad, sum_range_succ]; nlinarith only [positive]
  · intro h
    have compat := (exists_decisions_iff d (fun i k ↦ if i = 0 then A₁ k else bad k)
      (fun _ _ ↦ 0) 1 mono_d).mp h
    have impossible := (compat.2 0 (by decide) 1).1
    norm_num [d, A₁, bad, elevate, sum_range_succ] at impossible

private def initial : Decision 1 := ⟨{{0}}, ∅, by decide, by decide, by decide⟩
private def later : Decision 3 :=
  ⟨{{0}, {0, 1}, {0, 2}, {0, 1, 2}, {1, 2}}, {∅}, by decide, by decide, by decide⟩
private def tables : (i : ℕ) → Decision (d i) | 0 => initial | _ + 1 => later

private lemma extends_test : Extends initial later := by
  intro w hw
  exact (by decide : ∀ w ∈ (range 3).powerset,
    (w ∩ range 1 ∈ initial.yes → w ∈ later.yes) ∧ (w ∩ range 1 ∈ initial.no → w ∈ later.no))
    w (mem_powerset.mpr hw)

private lemma later_mass (p : unitInterval) :
    mass 3 (count 3 later.yes) p = (p : ℝ) + (1 - (p : ℝ)) * (p : ℝ) ^ 2 ∧
    mass 3 (count 3 later.no) p = (1 - (p : ℝ)) ^ 3 := by
  have y0 : count 3 later.yes 0 = 0 := by decide
  have y1 : count 3 later.yes 1 = 1 := by decide
  have y2 : count 3 later.yes 2 = 3 := by decide
  have y3 : count 3 later.yes 3 = 1 := by decide
  have n0 : count 3 later.no 0 = 1 := by decide
  have n1 : count 3 later.no 1 = 0 := by decide
  have n2 : count 3 later.no 2 = 0 := by decide
  have n3 : count 3 later.no 3 = 0 := by decide
  constructor <;> norm_num [mass, sum_range_succ, y0, y1, y2, y3, n0, n1, n2, n3]; ring

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (p : unitInterval) (X : ℕ → Ω → Bool)
    (ind : iIndepFun X μ) (law : ∀ i, MeasurePreserving (X i) μ (bernoulliMeasure true false p)) :
    μ.real {ω | heads X 3 ω ∉ later.yes ∧ heads X 3 ω ∉ later.no} =
      2 * (p : ℝ) * (1 - (p : ℝ)) ^ 2 := by
  rw [(decision_probabilities p X ind law later).2.2, (later_mass p).1, (later_mass p).2]; ring

example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (p : unitInterval) (X : ℕ → Ω → Bool)
    (ind : iIndepFun X μ) (law : ∀ i, MeasurePreserving (X i) μ (bernoulliMeasure true false p)) :
    (∫ ω, (1 : ℝ) + (if heads X 1 ω ∈ initial.yes then 0 else 2) ∂μ) = 3 - 2 * (p : ℝ) := by
  have h := expected_capped_flips d tables 1 mono_d (fun i hi ↦ by
    have : i = 0 := by omega
    subst i; exact extends_test) p X ind law
  have c0 : count 1 initial.yes 0 = 0 := by decide
  have c1 : count 1 initial.yes 1 = 1 := by decide
  have no k : count 1 initial.no k = 0 := by simp [initial, count]
  simp only [sum_range_one] at h
  have zero : mass 1 (count 1 initial.no) p = 0 := by simp [mass, no]
  have first : mass 1 (count 1 initial.yes) p = (p : ℝ) := by
    norm_num [mass, sum_range_succ, c0, c1]
  have E : (⋂ j ∈ range (0 + 1),
      {ω | heads X (d j) ω ∉ (tables j).yes ∧ heads X (d j) ω ∉ (tables j).no}) =
      {ω | heads X 1 ω ∉ initial.yes} := by ext; simp [tables, d, initial]
  rw [E] at h
  have F (ω : Ω) : ({ω | heads X 1 ω ∉ initial.yes} : Set Ω).indicator
      (fun _ ↦ ((d (0+1)-d 0:ℕ):ℝ)) ω = if heads X 1 ω ∈ initial.yes then 0 else 2 := by
    by_cases e : heads X 1 ω ∈ initial.yes <;> simp [e, d]
  simp_rw [F] at h
  have eq0 : (d 0 : ℝ) = 1 := by norm_num [d]
  have delta : ((d (0+1)-d 0 : ℕ):ℝ) = 2 := by norm_num [d]
  rw [eq0, delta, show mass (d 0) (count (d 0) (tables 0).no) p = 0 from zero,
    show mass (d 0) (count (d 0) (tables 0).yes) p = (p:ℝ) from first] at h
  rw [h]; ring


-- Start with HH accepted and TT rejected. Two more flips permit a terminal rule
-- splitting the six two-head words evenly, while respecting both inherited decisions.
private def two : Decision 2 := ⟨{{0, 1}}, {∅}, by decide, by decide, by decide⟩
private def acceptFour (k : ℕ) := if k = 2 then 3 else if k = 3 then 4 else if k = 4 then 1 else 0
private def rejectFour (k : ℕ) := if k = 0 then 1 else if k = 1 then 4 else if k = 2 then 3 else 0

example : ∃ t : Decision 4, Extends two t ∧
    (∀ k, count 4 t.yes k = acceptFour k ∧ count 4 t.no k = rejectFour k) ∧
    ∀ p : unitInterval, (p : ℝ) = 1 / 2 →
      mass 4 (count 4 t.yes) p = 1 / 2 ∧ mass 4 (count 4 t.no) p = 1 / 2 := by
  have room k : acceptFour k + rejectFour k ≤ Nat.choose 4 k := by
    by_cases h : k ≤ 4
    · interval_cases k <;> decide
    · simp [acceptFour, rejectFour, show k ≠ 0 by omega, show k ≠ 1 by omega,
        show k ≠ 2 by omega, show k ≠ 3 by omega, show k ≠ 4 by omega]
  have forced k : elevate 2 (count 2 two.yes) k ≤ acceptFour k ∧
      elevate 2 (count 2 two.no) k ≤ rejectFour k := by
    by_cases small : k ≤ 4
    · interval_cases k <;> decide
    · have zero (A : Finset (Finset ℕ)) : elevate 2 (count 2 A) k = 0 := by
        unfold elevate; apply sum_eq_zero; intro i _; by_cases hi : i ≤ 2
        · rw [Nat.choose_eq_zero_of_lt (show 2 < k - i by omega), mul_zero]
        · have noWords : (range 2).powersetCard i = ∅ :=
            powersetCard_eq_empty.mpr (by simpa using Nat.lt_of_not_ge hi)
          simp [count,noWords]
      simp [zero]
  obtain ⟨t,ext,cs⟩ := extend_one (by decide : 2 ≤ 4) two _ _ room forced
  refine ⟨t, ext, cs, fun p hp ↦ ?_⟩
  have yes := funext fun k ↦ (cs k).1
  have no := funext fun k ↦ (cs k).2
  rw [yes, no]; norm_num [mass, sum_range_succ, acceptFour, rejectFour, hp]

-- Two stages need not consume two distinct numbers of flips. At depth zero the only
-- word is the empty tape; a later stage may resolve it but may never revoke a rejection.
private def openZero : Decision 0 := ⟨∅, ∅, by decide, by decide, by decide⟩
private def rejectZero : Decision 0 := ⟨∅, {∅}, by decide, by decide, by decide⟩

example : Extends openZero rejectZero ∧ ¬ Extends rejectZero openZero := by
  constructor
  · intro w hw; simp [openZero]
  · intro h
    have rejected := (h ∅ (empty_subset _)).2
    simp [rejectZero, openZero] at rejected

end MathlibExtTest.FiniteBernoulliFactoryEnvelopes
