/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.LinearMultistepConvergence
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Regression tests for scalar multistep convergence and implicit solvability. -/

namespace MathlibExt.Analysis.Numerical.LinearMultistepData

open Filter Set
open scoped Topology NNReal

-- The strict bound works for a negative, nonmonic leading coefficient.
example : ∃! z : ℝ, (-2) * z = (1 : ℝ) * (1 + (-1) * z) - 3 :=
  existsUnique_implicit_step (by norm_num) (by norm_num) (g := id) (L := 1)
    LipschitzWith.id (by norm_num) 3 1

-- At equality (a=b=h=L=1), the identity field can make every state a valid next value.
example : ¬ ∃! z : ℝ, 1 * z = 1 * (0 + 1 * z) - 0 := by
  intro he
  exact zero_ne_one (he.unique (y₁ := 0) (y₂ := 1) (by norm_num) (by norm_num))

private theorem last_ne : (![1, -2, 1] : Fin 3 → ℝ) (Fin.last 2) ≠ 0 := by norm_num [Fin.last]
private theorem first_ne : (![1, -2, 1] : Fin 3 → ℝ) 0 ≠ 0 := by norm_num

-- The two-step second-difference method has the affine trace n*h on the zero field.
-- The first starting sample is exact and the second, h, tends to zero without being exact.
private theorem affine_trace {h : ℝ} (hh : 0 < h) :
    (linearMultistepMethod 2 (by decide) ![1, -2, 1] 0 last_ne (Or.inl first_ne)).IsTrace
      (fun _ _ ↦ 0) 0 1 h (fun s ↦ (s.val : ℝ) * h) (fun n ↦ (n : ℝ) * h) := by
  apply isTrace_iff.mpr
  refine ⟨by norm_num, hh, fun _ ↦ rfl, fun n _ ↦ ?_⟩
  simp [Fin.sum_univ_two, Fin.last, Nat.cast_add]
  ring

-- At x=1 each refined mesh gives the value 1, whereas the exact trajectory is zero.
-- This exercises the definition itself, including refinement with n*h fixed and inexact starts.
example : ¬ IsConvergent (k := 2) (by decide) ![1, -2, 1] 0 last_ne (Or.inl first_ne) := by
  intro hc
  have he := hc 0 1 0 (by norm_num) (fun _ _ ↦ 0) 0 continuousOn_const
    (fun _ _ ↦ LipschitzWith.const 0) (fun _ ↦ 0) rfl
    (fun t _ ↦ (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt)
    (fun h s ↦ (s.val : ℝ) * h) (fun s ↦ by
      have hid : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := (s.val : ℝ))).mul hid)
    1 (by constructor <;> norm_num) 1 (by norm_num)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp he
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let h : ℝ := 1 / ((n : ℝ) + 1)
  have hh : 0 < h := by dsimp [h]; positivity
  have hb : h ∈ Metric.ball (0 : ℝ) δ ∩ Ioi 0 :=
    ⟨by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hh] using hn, hh⟩
  have hgrid : ((n + 1 : ℕ) : ℝ) * h = 1 := by
    rw [Nat.cast_add, Nat.cast_one]
    exact mul_one_div_cancel (by positivity : (n : ℝ) + 1 ≠ 0)
  have hbad := hball hb (by norm_num [Fin.last]) _ (affine_trace hh) (n + 1) (by simpa using hgrid)
  change |((n + 1 : ℕ) : ℝ) * h - 0| < 1 at hbad
  rw [hgrid] at hbad
  norm_num at hbad

private noncomputable def backwardEuler : LinearMultistepData 1 :=
  linearMultistepMethod 1 (by decide) ![-1, 1] ![0, 1]
    (by norm_num [Fin.last]) (Or.inl (by norm_num))

private def oneWindow (tail : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 2
  | _ + 2 => tail

-- Backward Euler for y' = y from y₀ = 1: the update at h = X = 1/2 gives 2.
-- Values after that last in-range mesh point are arbitrary.
private theorem backwardTrace (tail : ℝ) :
    backwardEuler.IsTrace (fun _ y ↦ y) 0 (1/2) (1/2) ![1] (oneWindow tail) := by
  apply isTrace_iff.mpr
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · intro i
    fin_cases i
    rfl
  · intro n hn
    have hn' : (n : ℝ) ≤ 0 := by push_cast at hn; linarith
    have : n = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hn')
    subst n
    norm_num [oneWindow, Fin.last, Fin.sum_univ_one]

example : ∃ u, backwardEuler.IsTrace (fun _ y ↦ y) 0 (1/2) (1/2) ![1] u ∧ u 1 = 2 := by
  have hlip (t : ℝ) (_ : t ∈ Icc (0 : ℝ) (1/2)) : LipschitzWith 1 (fun y : ℝ ↦ y) :=
    LipschitzWith.id
  obtain ⟨u, hu⟩ : ∃ u, backwardEuler.IsTrace (fun _ y ↦ y) 0 (1/2) (1/2) ![1] u :=
    exists_isTrace (by norm_num) (by norm_num) hlip (by norm_num [Fin.last]) _
  exact ⟨u, hu, isTrace_eq_on_mesh hu (backwardTrace 0) hlip (by norm_num [Fin.last]) 1
    (by norm_num)⟩

example : ∃ u v, backwardEuler.IsTrace (fun _ y ↦ y) 0 (1/2) (1/2) ![1] u ∧
    backwardEuler.IsTrace (fun _ y ↦ y) 0 (1/2) (1/2) ![1] v ∧ u 2 ≠ v 2 :=
  ⟨_, _, backwardTrace 0, backwardTrace 1, zero_ne_one⟩

-- Even on a singleton interval, observation at its initial point uses a genuine index (zero).
-- A start may disagree with the initial value at every positive step and still converge to it.
example {h : ℝ} (hh : 0 < h) {u : ℕ → ℝ}
    (hu : backwardEuler.IsTrace (fun _ y ↦ y) 3 3 h ![3 + h] u)
    (n : ℕ) (hit : (n : ℝ) * h = 3 - 3) : |u n - 3| = h := by
  have he : (n : ℝ) * h = 0 := by simpa using hit
  have hn : n = 0 := by exact_mod_cast (mul_eq_zero.mp he).resolve_right hh.ne'
  subst n
  have hz := (isTrace_iff.mp hu).2.2.1 (0 : Fin 1)
  change u 0 = 3 + h at hz
  rw [hz, add_sub_cancel_left, abs_of_pos hh]

end MathlibExt.Analysis.Numerical.LinearMultistepData
