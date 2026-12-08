/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.SingularStrategyClassificationLocalInvasion
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Domains.Biology.Ecology.SingularStrategyClassification
open WantedExt.Biology.Ecology.SingularStrategyClassificationWanted
  (IsSingular fitnessGradient sxx syy)

private lemma isSingular_quad_sub_sq :
    IsSingular (fun x y : ℝ => (y - x) ^ 2) 0 where
  contDiff := (contDiff_snd.sub contDiff_fst).pow 2
  diag x := by ring
  gradient_eq_zero := by
    have hfun : (fun y : ℝ => (y - 0) ^ 2) = fun y : ℝ => y ^ 2 := by ext y; ring
    rw [fitnessGradient, hfun]
    have hd : HasDerivAt (fun y : ℝ => y ^ 2) 0 0 := by
      simpa using hasDerivAt_pow 2 (0 : ℝ)
    exact hd.deriv

-- Positive `s_yy` at `x* = 0`: nearby mutants invade `0`.
example : ∃ δ > 0, ∀ y : ℝ, 0 < |y - 0| → |y - 0| < δ → 0 < (y - 0) ^ 2 := by
  apply (uninvadable_of_syy_neg_and_invadable_of_syy_pos isSingular_quad_sub_sq).2
  have h1 : (fun y : ℝ => deriv (fun y' : ℝ => (y' - 0) ^ 2) y) = fun y : ℝ => 2 * y := by
    ext y
    have hfun : (fun y' : ℝ => (y' - 0) ^ 2) = fun y' : ℝ => y' ^ 2 := by ext y'; ring
    rw [hfun]
    have hd : HasDerivAt (fun y' : ℝ => y' ^ 2) (2 * y) y := by
      simpa using hasDerivAt_pow 2 y
    exact hd.deriv
  have h2 : HasDerivAt (fun y : ℝ => 2 * y) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
  rw [syy, h1, h2.deriv]
  norm_num

-- Positive `s_xx` at `x* = 0`: `0` invades nearby residents.
example : ∃ δ > 0, ∀ x : ℝ, 0 < |x - 0| → |x - 0| < δ → 0 < (0 - x) ^ 2 := by
  apply invades_nearby_residents isSingular_quad_sub_sq
  have h1 : (fun x : ℝ => deriv (fun x' : ℝ => (0 - x') ^ 2) x) = fun x : ℝ => 2 * x := by
    ext x
    have hfun : (fun x' : ℝ => (0 - x') ^ 2) = fun x' : ℝ => x' ^ 2 := by
      ext x'; ring
    rw [hfun]
    have hd : HasDerivAt (fun x' : ℝ => x' ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    exact hd.deriv
  have h2 : HasDerivAt (fun x : ℝ => 2 * x) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul 2
  rw [sxx, h1, h2.deriv]
  norm_num

-- Negative `s_yy` at a nonzero singular strategy `x* = 3`: ESS-stable against nearby mutants.
example : ∃ δ > 0, ∀ y : ℝ, 0 < |y - 3| → |y - 3| < δ → (3 - y) * (3 + y - 6) < 0 := by
  let s : ℝ → ℝ → ℝ := fun x y => (x - y) * (x + y - 6)
  have hslice : (fun y : ℝ => s 3 y) = fun y : ℝ => (-1 : ℝ) * (y - 3) ^ 2 := by
    ext y; dsimp only [s]; ring
  have hd_slice (y : ℝ) : HasDerivAt (fun y' : ℝ => s 3 y') (-2 * (y - 3)) y := by
    rw [hslice]
    have hpow : HasDerivAt (fun y' : ℝ => (y' - 3) ^ 2) (2 * (y - 3)) y := by
      simpa [Function.comp_def] using
        (hasDerivAt_pow 2 (y - 3)).comp y ((hasDerivAt_id y).sub_const 3)
    simpa [mul_assoc] using hpow.const_mul (-1 : ℝ)
  have hs : IsSingular s 3 := by
    refine ⟨(contDiff_fst.sub contDiff_snd).mul
        ((contDiff_fst.add contDiff_snd).sub contDiff_const),
      fun x => by dsimp only [s]; ring, ?_⟩
    rw [fitnessGradient, (hd_slice 3).deriv]
    norm_num
  apply (uninvadable_of_syy_neg_and_invadable_of_syy_pos hs).1
  have h1 : (fun y : ℝ => deriv (fun y' : ℝ => s 3 y') y) = fun y : ℝ => -2 * (y - 3) := by
    ext y
    exact (hd_slice y).deriv
  have h2 : HasDerivAt (fun y : ℝ => -2 * (y - 3)) (-2) 3 := by
    simpa using ((hasDerivAt_id (3 : ℝ)).sub_const 3).const_mul (-2)
  rw [syy, h1, h2.deriv]
  norm_num

-- Away from a singular strategy: for `s(x, y) = y - x` the selection gradient is `1 ≠ 0`, so a
-- nearby mutant `y` and the resident `0` have invasion fitnesses of opposite signs.
example : ∃ δ > 0, ∀ y : ℝ, 0 < |y - 0| → |y - 0| < δ → (y - 0) * (0 - y) < 0 := by
  refine mul_neg_of_fitnessGradient_ne_zero (s := fun x y : ℝ => y - x) (by fun_prop)
    (Filter.Eventually.of_forall fun t => sub_self t) ?_
  have hd : HasDerivAt (fun y : ℝ => y - 0) 1 0 := (hasDerivAt_id 0).sub_const 0
  simp only [fitnessGradient]
  rw [hd.deriv]
  norm_num
