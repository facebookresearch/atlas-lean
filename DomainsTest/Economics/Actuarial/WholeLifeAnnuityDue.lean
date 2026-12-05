/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import Domains.Economics.Actuarial.WholeLifeAnnuityDue
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.NormNum

/-! Whole-life insurance for death exactly at the second anniversary. -/

open Actuarial Filter MeasureTheory
open scoped NNReal Topology

private noncomputable abbrev P : Measure Unit := Measure.dirac ()
private noncomputable def S (k : ℕ) : ℝ := P.real {(_ : Unit) | (k : ℝ≥0) < 2}

private theorem survival (k : ℕ) : S k = if k < 2 then 1 else 0 := by
  classical
  by_cases h : k < 2
  · have ht : (k : ℝ≥0) < 2 := by exact_mod_cast h
    simp [S, ht, h]
  · have ht : ¬ (k : ℝ≥0) < 2 := by exact_mod_cast h
    simp [S, ht, h]

private theorem due (v : ℝ) : (fun k : ℕ => v ^ k * S k) =
    (fun k => if k = 0 then 1 else 0) + (fun k => if k = 1 then v else 0) := by
  funext k
  rcases k with _ | ⟨_ | k⟩ <;> simp [survival]

private theorem death (v : ℝ) : (fun k : ℕ => v ^ (k + 1) * (S k - S (k + 1))) =
    (fun k => if k = 1 then v ^ 2 else 0) := by
  funext k
  rcases k with _ | ⟨_ | k⟩ <;> simp [survival]

-- Price the two streams independently: the payment at date 2 is discounted by v²,
-- and the two payments at dates 0 and 1 are worth 1 + v. No maturity benefit remains.
private theorem prices (v : ℝ) : HasSum (fun k => v ^ k * S k) (1 + v) ∧
    HasSum (fun k => v ^ (k + 1) * (S k - S (k + 1))) (v ^ 2) := by
  rw [due, death]
  exact ⟨(hasSum_ite_eq 0 (1 : ℝ)).add (hasSum_ite_eq 1 v), hasSum_ite_eq 1 (v ^ 2)⟩

-- Exercise the public infinite-horizon theorem on a finite-support lifetime. These
-- hypotheses also permit v = 1 and v > 1; they do not require a positive interest rate.
private theorem identity (v : ℝ) (hv : 0 < v) : v ^ 2 = 1 - (1 - v) * (1 + v) := by
  have h := prices v
  have h₀ : P.real {(_ : Unit) | (0 : ℝ≥0) < (2 : ℝ≥0)} = 1 := by norm_num
  have conclusion := wholeLife_annuityDue_identity P (T := fun _ => 2) measurable_const v hv h₀
    h.1.summable h.2.summable h.1.summable.tendsto_atTop_zero
  calc
    v ^ 2 = ∑' k, v ^ (k + 1) * (S k - S (k + 1)) := h.2.tsum_eq.symm
    _ = 1 - (1 - v) * ∑' k, v ^ k * S k := by simpa only [S] using conclusion.2.2
    _ = _ := by rw [h.1.tsum_eq]

-- Check the limits of the finite expected cash flows themselves, not only their identity.
example (v : ℝ) (hv : 0 < v) :
    Tendsto (fun n => ∫ ω, ∑ k ∈ Finset.range n,
      {(_ : Unit) | (k : ℝ≥0) < 2 ∧ (2 : ℝ≥0) ≤ ((k + 1 : ℕ) : ℝ≥0)}.indicator
        (fun _ ↦ v ^ (k + 1)) ω ∂P) atTop (𝓝 (v ^ 2)) ∧
    Tendsto (fun n => lifeAnnuityValue P (Finset.range n) (fun k ↦ (k : ℝ≥0))
      (fun _ ↦ 1) (fun k ↦ v ^ k) (fun _ ↦ 2)) atTop (𝓝 (1 + v)) := by
  have h := prices v
  have h₀ : P.real {(_ : Unit) | (0 : ℝ≥0) < (2 : ℝ≥0)} = 1 := by norm_num
  have result := wholeLife_annuityDue_identity P (T := fun _ => 2) measurable_const v hv h₀
    h.1.summable h.2.summable h.1.summable.tendsto_atTop_zero
  rw [← h.2.tsum_eq, ← h.1.tsum_eq]
  exact ⟨result.1, result.2.1⟩

example : (3 / 4 : ℝ) ^ 2 = 1 - (1 - 3 / 4) * (1 + 3 / 4) := identity _ (by norm_num)
example : (1 : ℝ) ^ 2 = 1 - (1 - 1) * (1 + 1) := identity _ (by norm_num)
example : (2 : ℝ) ^ 2 = 1 - (1 - 2) * (1 + 2) := identity _ (by norm_num)
