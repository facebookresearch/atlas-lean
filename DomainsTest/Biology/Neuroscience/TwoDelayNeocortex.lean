/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.TwoDelayNeocortex
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Ordinary module-client checks for the two-delay neocortex model -/

namespace DomainsTest.Biology.Neuroscience.TwoDelayNeocortex

open Domains.Biology.Neuroscience.TwoDelayNeocortex MathlibExt.Analysis.ODE.DelayInstability

private def lags : Delays := ⟨1, 2, by norm_num, by norm_num⟩

local notation "τ" => max lags.selfLag lags.crossLag

private def sample : C(Window lags, ℝ × ℝ) :=
  ⟨fun t => (1 + t.1, 2 - t.1), (continuous_const.add continuous_subtype_val).prodMk
    (continuous_const.sub continuous_subtype_val)⟩

-- At times 0, -1, -2 the two components supply different inputs to the two feedback terms.
example : field lags (fun x => x) 2 3 1 1 sample = (11, -11) := by
  norm_num [field, sample, lags, Delays.now, Delays.selfTime, Delays.crossTime]

-- Nonlinear, nonzero equilibrium at s = 1, with strictly increasing normalized law x + x³.
private def firing (x : ℝ) := x + x ^ 3

private theorem firing_increasing : StrictMono firing := by
  intro x y h
  exact add_lt_add h ((Odd.strictMono_pow (by decide : Odd 3)) h)

example : field lags firing 1 (3 / 2) 1 1 (.const _ (1, 1)) = 0 := by
  apply (equilibrium_iff lags firing_increasing (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 1 1).mpr
  norm_num [firing]

example : field lags firing 1 (3 / 2) 1 1 (.const _ (1, -1)) ≠ 0 := by
  intro h
  have := ((equilibrium_iff lags firing_increasing (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) 1 (-1)).mp h).1
  norm_num at this

-- The local derivative 4 at the nonzero equilibrium is not the slope 1 at the origin.
example : fderiv ℝ (field lags firing 1 (3 / 2) 1 1) (.const _ (1, 1)) sample = (23, -20) := by
  have h : HasDerivAt firing 4 (1 * 1) := by
    convert (hasDerivAt_id (1 : ℝ)).add (hasDerivAt_pow 3 (1 : ℝ)) using 1 <;>
      first | rfl | norm_num
  rw [(hasFDerivAt_field lags 1 (3 / 2) 1 1 1 4 4 h h).fderiv]
  norm_num [historyOperator_apply, sample, lags, Delays.now, Delays.selfTime, Delays.crossTime]

-- With self-gain 1 and cross-gain 2, a nonzero constant mode is symmetric, not antisymmetric.
example : IsSolution τ (historyOperator lags (1 : ℂ) 2) (expSolution 0 ((1, 1) : ℂ × ℂ)) := by
  apply (zero_mode_iff lags (by norm_num) (by norm_num) (1, 1) (by simp)).mpr
  norm_num

example : ¬ IsSolution τ (historyOperator lags (1 : ℂ) 2) (expSolution 0 ((1, -1) : ℂ × ℂ)) := by
  intro h
  have := ((zero_mode_iff lags (k₁ := 1) (k₂ := 2) (by norm_num) (by norm_num)
    (1, -1) (by simp)).mp (by simpa using h)).2
  norm_num at this

example : ¬ ∃ v : ℂ × ℂ, v ≠ 0 ∧
    IsSolution τ (historyOperator lags (1 : ℂ) 1) (expSolution 0 v) := by
  intro h
  have := (exists_zero_mode_iff lags (k₁ := 1) (k₂ := 1) (by norm_num) (by norm_num)).mp
    (by simpa using h)
  norm_num at this

-- At zero cross-gain both factors coincide: separation need not hold if zero is admitted.
example (z : ℂ) : diagonal lags 1 z - crossTerm lags 0 z =
    diagonal lags 1 z + crossTerm lags 0 z := by
  simp [crossTerm]

-- A normalized strictly increasing cubic can have a flat sample at 1.
private noncomputable def flatFiring (x : ℝ) := ((x - 1) ^ 3 + 1) / 3

private theorem flat_increasing : StrictMono flatFiring := by
  intro x y h
  apply div_lt_div_of_pos_right _ (by norm_num)
  exact add_lt_add_left ((Odd.strictMono_pow (by decide : Odd 3)) (sub_lt_sub_right h 1)) 1

private theorem flat_derivative (x : ℝ) : HasDerivAt flatFiring ((x - 1) ^ 2) x := by
  have h := (((hasDerivAt_id x).sub_const 1).pow 3).add_const 1
  convert h.div_const 3 using 1 <;> first | rfl | (simp only [id_eq]; ring)

example : StrictMono flatFiring ∧ flatFiring 0 = 0 ∧ deriv flatFiring 0 = 1 ∧
    deriv flatFiring 1 = 0 := by
  refine ⟨flat_increasing, ?_, ?_, ?_⟩
  · norm_num [flatFiring]
  · rw [(flat_derivative 0).deriv]; norm_num
  · rw [(flat_derivative 1).deriv]; norm_num

-- An actual decaying antisymmetric mode: self-gain zero, cross-gain exp(-4), delays 1 and 2.
example : IsSolution τ (historyOperator lags (0 : ℂ) (Real.exp (-4)))
    (expSolution (-2) ((1, -1) : ℂ × ℂ)) := by
  apply (mode_iff_factors lags 0 (Real.exp_pos _).ne' (-2) (1, -1) (by simp)).mpr
  right
  refine ⟨?_, by simp⟩
  norm_num [diagonal, crossTerm, lags, Complex.ofReal_exp, ← Complex.exp_add]

-- With zero cross- and self-gain, z = −1 supports even a single-coordinate mode.
example : IsSolution τ (historyOperator lags (0 : ℂ) 0) (expSolution (-1) ((1, 0) : ℂ × ℂ)) := by
  rw [isSolution_expSolution_iff, historyOperator_apply]
  norm_num [expSegment_apply, Delays.now]

-- A signed cross-gain of −2 supports the antisymmetric constant mode, with self-gain 1.
example : IsSolution τ (historyOperator lags (1 : ℂ) ((-2 : ℝ) : ℂ))
    (expSolution 0 ((1, -1) : ℂ × ℂ)) := by
  apply (mode_iff_factors lags 1 (k₂ := -2) (by norm_num) 0 (1, -1) (by simp)).mpr
  right
  norm_num [diagonal, crossTerm]

-- All four entries, including the signs of both cross terms, at arbitrary real gains.
example (d : Delays) (k₁ k₂ : ℝ) (z : ℂ) :
    let A := characteristic d k₁ k₂ z
    A 0 0 = diagonal d k₁ z ∧ A 0 1 = -crossTerm d k₂ z ∧
      A 1 0 = -crossTerm d k₂ z ∧ A 1 1 = diagonal d k₁ z := by
  exact ⟨rfl, rfl, rfl, rfl⟩

-- Unequal coordinates ensure this tests the full action, not just a symmetry eigendirection.
example (d : Delays) (k₁ k₂ : ℝ) (z : ℂ) :
    (characteristic d k₁ k₂ z).mulVec ![2, 3] =
      ![2 * diagonal d k₁ z - 3 * crossTerm d k₂ z,
        3 * diagonal d k₁ z - 2 * crossTerm d k₂ z] := by
  ext i
  fin_cases i <;> simp [characteristic, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

end DomainsTest.Biology.Neuroscience.TwoDelayNeocortex
