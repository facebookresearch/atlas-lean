/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Classical.IntrogressedGeneFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Filter Function Topology
open Domains.Biology.PopulationGenetics.Classical.IntrogressedGeneFlow

-- A test-only iteration of the two update equations, not an evaluation of the closed forms.
private noncomputable def step (q s : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - s) * (1 - q) * z.1, z.2 + q * z.1)

-- At t = 2 the linked and escaped components are (9/320, 11/160) on the autosome
-- and (5/144, 17/360) on the X. In particular, the two totals differ.
example :
    let a := (step (1 / 4) (1 / 2))^[2] (1 / 5, 0)
    let x := (step (1 / 6) (1 / 2))^[2] (1 / 5, 0)
    a.1 + a.2 = 31 / 320 ∧ x.1 + x.2 = 59 / 720 := by
  norm_num [iterate_succ_apply', step]

-- In the same example, y + (2/5)x is constant at 2/25: a step adds x/4 to y
-- and subtracts (5/8)x from x. The linked component tends to zero.
example : Tendsto (fun t : ℕ =>
    let z := (step (1 / 4) (1 / 2))^[t] (1 / 5, 0)
    (z.1 + z.2) / (1 / 5)) atTop (𝓝 (2 / 5)) := by
  have h : ∀ t : ℕ, let z := (step (1 / 4) (1 / 2))^[t] (1 / 5, 0)
      z.1 = (1 / 5) * (3 / 8 : ℝ) ^ t ∧ z.2 + (2 / 5) * z.1 = 2 / 25 := by
    intro t
    induction t with
    | zero => norm_num
    | succ t ih =>
      dsimp only at ih ⊢
      rw [iterate_succ_apply']
      simp only [step]
      constructor
      · rw [ih.1, pow_succ]
        ring
      · linarith [ih.2]
  have hp : Tendsto (fun t : ℕ => (3 / 8 : ℝ) ^ t) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun t : ℕ => 2 / 5 + (3 / 5 : ℝ) * (3 / 8 : ℝ) ^ t)
      atTop (𝓝 (2 / 5)) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hp) :
        Tendsto _ _ (𝓝 ((2 / 5 : ℝ) + (3 / 5 : ℝ) * 0)))
  refine hlim.congr (fun t => ?_)
  dsimp only
  linarith [(h t).1, (h t).2]

-- Neither trajectory gains or loses copies when selection and recombination are zero.
example (t : ℕ) : (step 0 0)^[t] (1 / 5, 0) = (1 / 5, 0) := by
  apply iterate_fixed
  norm_num [step]

-- A zero-size pulse cannot create donor ancestry, even with selection and recombination.
example (q s : ℝ) (t : ℕ) : (step q s)^[t] (0, 0) = (0, 0) := by
  apply iterate_fixed
  simp [step]

-- Client check: the public factors give the independently computed totals and the limit.
example :
    let a := fun t : ℕ => (step (1 / 4) (1 / 2))^[t] (1 / 5, 0)
    let x := fun t : ℕ => (step (1 / 6) (1 / 2))^[t] (1 / 5, 0)
    (a 2).1 + (a 2).2 = 31 / 320 ∧ (x 2).1 + (x 2).2 = 59 / 720 ∧
      Tendsto (fun t : ℕ => ((a t).1 + (a t).2) / (1 / 5)) atTop (𝓝 (2 / 5)) := by
  dsimp only
  let a := fun t : ℕ => (step (1 / 4) (1 / 2))^[t] (1 / 5, 0)
  let x := fun t : ℕ => (step (1 / 6) (1 / 2))^[t] (1 / 5, 0)
  have ha₀ : (a 0).1 = 1 / 5 ∧ (a 0).2 = 0 := ⟨rfl, rfl⟩
  have hx₀ : (x 0).1 = 1 / 5 ∧ (x 0).2 = 0 := ⟨rfl, rfl⟩
  have ha (t : ℕ) :
      (a (t + 1)).1 = (1 - 1 / 2) * (1 - 1 / 4) * (a t).1 ∧
      (a (t + 1)).2 = (a t).2 + 1 / 4 * (a t).1 := by
    simp only [a, iterate_succ_apply', step, and_self]
  have hx (t : ℕ) :
      (x (t + 1)).1 = (1 - 1 / 2) * (1 - 2 / 3 * (1 / 4)) * (x t).1 ∧
      (x (t + 1)).2 = (x t).2 + 2 / 3 * (1 / 4) * (x t).1 := by
    simp only [x, iterate_succ_apply', step]
    norm_num
  have h := single_pulse_gene_flow (1 / 5) (1 / 4) (1 / 2)
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Ico])
    (fun t => (a t).1) (fun t => (a t).2) (fun t => (x t).1) (fun t => (x t).2)
    ha₀ hx₀ ha hx
  let u : ℝ := (1 - 1 / 2) * (1 - 1 / 4)
  have hA₂ := (h.1 2).1
  have hX₂ := (h.1 2).2
  have hn := h.2 (by norm_num)
  have hAlt₂ : (a 2).1 + (a 2).2 = (1 / 5) * ((u ^ 2 * (1 - 1 / 4 - u) + 1 / 4) / (1 - u)) :=
    hA₂.trans (congrArg ((1 / 5 : ℝ) * ·) (hn.2.2.1 2))
  norm_num [u] at hAlt₂
  norm_num at hX₂
  refine ⟨hAlt₂, hX₂, ?_⟩
  convert hn.2.2.2.1 using 1
  · funext t
    rw [(h.1 t).1]
    ring
  · norm_num

-- Client check on the branch where the closed forms would have zero denominator.
example (t : ℕ) :
    let z := (step 0 0)^[t] (1 / 5, 0)
    z.1 + z.2 = 1 / 5 ∧ z.1 + z.2 = 1 / 5 := by
  let z := fun n : ℕ => (step 0 0)^[n] (1 / 5, 0)
  have h₀ : (z 0).1 = 1 / 5 ∧ (z 0).2 = 0 := ⟨rfl, rfl⟩
  have ha (n : ℕ) :
      (z (n + 1)).1 = (1 - 0) * (1 - 0) * (z n).1 ∧
      (z (n + 1)).2 = (z n).2 + 0 * (z n).1 := by
    simp only [z, iterate_succ_apply', step, and_self]
  have hx (n : ℕ) :
      (z (n + 1)).1 = (1 - 0) * (1 - 2 / 3 * 0) * (z n).1 ∧
      (z (n + 1)).2 = (z n).2 + 2 / 3 * 0 * (z n).1 := by
    simpa only [mul_zero] using ha n
  have h := single_pulse_gene_flow (1 / 5) 0 0
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Ico])
    (fun n => (z n).1) (fun n => (z n).2) (fun n => (z n).1) (fun n => (z n).2) h₀ h₀ ha hx
  simpa [z] using h.1 t
