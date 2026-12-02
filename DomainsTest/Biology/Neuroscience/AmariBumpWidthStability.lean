/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.AmariBumpWidthStability
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Amari's stability criterion for bump widths

The Gaussian kernel and its negation give repelling and attracting equilibria at width `1`.
The tests check the residual signs on both sides of that width.

Source: S. Amari, "Dynamics of pattern formation in lateral-inhibition type neural fields",
Biol. Cybern. 27 (1977) 77–87.
-/

namespace DomainsTest.Biology.Neuroscience.AmariBumpWidthStability

open WantedExt.Biology.Neuroscience.AmariBumpWanted
open Domains.Biology.Neuroscience.AmariBumpWidthStability

private noncomputable def gaussian (x : ℝ) : ℝ := Real.exp (-(x ^ 2))

private theorem gaussian_isKernel : IsKernel gaussian := by
  refine ⟨Real.continuous_exp.comp (continuous_id.pow 2).neg, ?_, ?_⟩
  · intro x
    simp [gaussian]
  · change MeasureTheory.Integrable (fun x : ℝ => Real.exp (-(x ^ 2)))
    simpa only [neg_mul, one_mul] using
      integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)

private theorem gaussian_repels : ∃ ε > 0, ε ≤ 1 ∧ ∀ t, 0 < t → t < ε →
    0 < kernelPrimitive gaussian (1 + t) - kernelPrimitive gaussian 1 ∧
      kernelPrimitive gaussian (1 - t) - kernelPrimitive gaussian 1 < 0 := by
  have hpos : 0 < gaussian 1 := Real.exp_pos _
  rcases (width_stability gaussian_isKernel (by norm_num : (0 : ℝ) < 1)
    (by simp : kernelPrimitive gaussian 1 + 0 = kernelPrimitive gaussian 1)).2 hpos with
    ⟨δ, hδ, hlocal⟩
  refine ⟨min δ 1, lt_min hδ (by norm_num), min_le_right δ 1, ?_⟩
  intro t ht hε
  have htδ : t < δ := hε.trans_le (min_le_left δ 1)
  have hr := hlocal (1 + t) (by simpa [abs_of_pos ht] using ht)
    (by simpa [abs_of_pos ht] using htδ)
  have hl := hlocal (1 - t) (by simpa [abs_of_pos ht] using ht)
    (by simpa [abs_of_pos ht] using htδ)
  simp only [add_sub_cancel_left, sub_sub_cancel_left, add_zero] at hr hl
  constructor <;> nlinarith

private theorem negative_gaussian_attracts : ∃ ε > 0, ε ≤ 1 ∧ ∀ t, 0 < t → t < ε →
    kernelPrimitive (fun x => -gaussian x) (1 + t) -
        kernelPrimitive (fun x => -gaussian x) 1 < 0 ∧
      0 < kernelPrimitive (fun x => -gaussian x) (1 - t) -
        kernelPrimitive (fun x => -gaussian x) 1 := by
  have hw : IsKernel (fun x => -gaussian x) :=
    ⟨gaussian_isKernel.continuous.neg,
      fun x => congrArg Neg.neg (gaussian_isKernel.even x), gaussian_isKernel.integrable.neg⟩
  have hneg : -gaussian 1 < 0 := neg_neg_of_pos (Real.exp_pos _)
  rcases (width_stability hw (by norm_num : (0 : ℝ) < 1)
    (by simp : kernelPrimitive (fun x => -gaussian x) 1 + 0 =
      kernelPrimitive (fun x => -gaussian x) 1)).1 hneg with ⟨δ, hδ, hlocal⟩
  refine ⟨min δ 1, lt_min hδ (by norm_num), min_le_right δ 1, ?_⟩
  intro t ht hε
  have htδ : t < δ := hε.trans_le (min_le_left δ 1)
  have hr := hlocal (1 + t) (by simpa [abs_of_pos ht] using ht)
    (by simpa [abs_of_pos ht] using htδ)
  have hl := hlocal (1 - t) (by simpa [abs_of_pos ht] using ht)
    (by simpa [abs_of_pos ht] using htδ)
  simp only [add_sub_cancel_left, sub_sub_cancel_left, add_zero] at hr hl
  constructor <;> nlinarith

end DomainsTest.Biology.Neuroscience.AmariBumpWidthStability
