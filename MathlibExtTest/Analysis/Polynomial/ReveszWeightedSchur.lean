/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Polynomial.ReveszWeightedSchur
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ReveszWeightedSchurTest
open Polynomial Complex Set

private noncomputable def supNorm (p : ℂ[X]) := sSup ((fun x : ℝ ↦ ‖p.eval (x : ℂ)‖) '' Icc (-1) 1)
private noncomputable def weighted (p : ℂ[X]) :=
  sSup ((fun x : ℝ ↦ (1 - x ^ 2) * ‖p.eval (x : ℂ)‖) '' Icc (-1) 1)

-- The reflected extremizer with a nonreal leading coefficient attains 27 / 16.
example : let p : ℂ[X] := C I * (1 - X)
    supNorm p = (27 / 16) * weighted p := by
  let p : ℂ[X] := C I * (1 - X)
  have deg : p.natDegree ≤ 1 := by
    rw [show p = _ from rfl, natDegree_C_mul I_ne_zero]
    exact natDegree_sub_le .. |>.trans (by simp)
  have free (z : ℂ) (hz : ‖z‖ < 1) : p.eval z ≠ 0 := by
    simp only [p, eval_mul, eval_C, eval_sub, eval_one, eval_X]
    apply mul_ne_zero I_ne_zero; intro e; rw [← sub_eq_zero.mp e] at hz; simp at hz
  have h := (revesz_weighted_schur 1 (by decide) 1 (by norm_num) p deg free).2.mpr
    ⟨I, Or.inr (by simp [p])⟩
  change supNorm p = 27 / 16 * weighted p
  norm_num at h; exact h

-- X−i has its only zero on the unit circle, but not at either real endpoint; the bound is strict.
example : let p : ℂ[X] := X - C I
    supNorm p < (27 / 16) * weighted p := by
  let p : ℂ[X] := X - C I
  have free (z : ℂ) (hz : ‖z‖ < 1) : p.eval z ≠ 0 := by
    simp only [p, eval_sub, eval_X, eval_C]; intro e; rw [sub_eq_zero.mp e] at hz; simp at hz
  have ⟨le, iff⟩ := revesz_weighted_schur 1 (by decide) 1 (by norm_num) p (by simp [p]) free
  have no : ¬ ∃ c : ℂ, p = C c * (1 + X) ^ 1 ∨ p = C c * (1 - X) ^ 1 := by
    rintro ⟨c, e | e⟩
    · have t := congrArg (eval (-1)) e; norm_num [p] at t
      have h := congrArg Complex.im t; norm_num at h
    · have t := congrArg (eval 1) e; norm_num [p] at t
      have h := congrArg Complex.im t; norm_num at h
  have strict := lt_of_le_of_ne le (fun e ↦ no (iff.mp e))
  change supNorm p < 27 / 16 * weighted p
  norm_num at strict; exact strict

-- A polynomial of degree strictly below the bound need not attain it, even for fractional weights.
example (α : ℝ) (hα : 0 < α) :
    let K := (2 + 2 * α) ^ (2 + 2 * α) / ((2 + α) ^ (2 + α) * (4 * α) ^ α)
    supNorm 1 < K * sSup ((fun x : ℝ ↦ (1 - x ^ 2) ^ α) '' Icc (-1) 1) := by
  have ⟨le, iff⟩ := revesz_weighted_schur 2 (by decide) α hα 1 (by simp) (by simp)
  have strict := lt_of_le_of_ne le (fun e ↦ by
    obtain ⟨c, h | h⟩ := iff.mp e
    · have t := congrArg (eval (-1)) h; norm_num at t
    · have t := congrArg (eval 1) h; norm_num at t)
  simpa [supNorm] using strict

end ReveszWeightedSchurTest
