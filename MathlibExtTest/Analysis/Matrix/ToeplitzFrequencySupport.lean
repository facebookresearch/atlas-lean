/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.ToeplitzFrequencySupport
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Matrix Real
open scoped ComplexOrder ComplexConjugate

namespace ToeplitzFrequencySupportTest

private abbrev Two := Matrix (Fin 2) (Fin 2) ℂ
private noncomputable def atom (f : ℝ) : Two :=
  let z := Complex.exp (((2 * π * f : ℝ) : ℂ) * Complex.I)
  of fun i j ↦ z ^ i.val * conj (z ^ j.val)

private noncomputable def localizer (l h : ℝ) (T : Two) : Matrix (Fin 1) (Fin 1) ℂ :=
  let σ : ℝ := if l < h then 1 else if h < l then -1 else 0
  let a := Complex.exp (((π * (l + h) : ℝ) : ℂ) * Complex.I) * (σ : ℂ)
  let b : ℝ := -2 * Real.cos (π * (h - l)) * σ
  of fun i j ↦ a * T i.castSucc j.succ + (b : ℂ) * T i.castSucc j.castSucc +
    conj a * T i.succ j.castSucc

private lemma test_atom {l h f : ℝ} (hl : l ∈ Set.Ico 0 1) (hh : h ∈ Set.Ico 0 1)
    (hf : f ∈ Set.Ico 0 1) (hne : l ≠ h) : (localizer l h (atom f)).PosSemidef ↔
      if l < h then l ≤ f ∧ f ≤ h else l ≤ f ∨ f ≤ h := by
  have H := Matrix.toeplitz_arc_localizer_posSemidef_iff (n := 1) (r := 1) hl hh hne
    (by decide) (fun _ ↦ f) (fun _ ↦ 1) (fun _ ↦ hf) (fun _ _ _ ↦ Subsingleton.elim _ _)
    (fun _ ↦ zero_lt_one) (atom f) (by intro i j; simp [atom])
  simpa only [localizer, Fin.forall_fin_one] using H

-- An arbitrarily small positive step beyond the upper endpoint is detected, while the
-- endpoint itself is accepted. This distinguishes a closed arc from an open or enlarged one.
example {ε : ℝ} (he : 0 < ε) (he' : ε < 1/2) :
    (localizer 0 (1/2) (atom (1/2))).PosSemidef ∧
      ¬(localizer 0 (1/2) (atom (1/2 + ε))).PosSemidef := by
  have hh : (1/2 : ℝ) ∈ Set.Ico 0 1 := by constructor <;> norm_num
  have hf : (1/2 + ε) ∈ Set.Ico (0 : ℝ) 1 := by constructor <;> linarith
  have hl : (0 : ℝ) ∈ Set.Ico 0 1 := by constructor <;> norm_num
  rw [test_atom hl hh hh (by norm_num), test_atom hl hh hf (by norm_num)]
  norm_num [he]

-- The arc from 3/4 to 1/4 wraps around zero. It includes zero but excludes the midpoint 1/2.
example : (localizer (3/4) (1/4) (atom 0)).PosSemidef ∧
    ¬(localizer (3/4) (1/4) (atom (1/2))).PosSemidef := by
  have hl : (3/4 : ℝ) ∈ Set.Ico 0 1 := by constructor <;> norm_num
  have hh : (1/4 : ℝ) ∈ Set.Ico 0 1 := by constructor <;> norm_num
  rw [test_atom hl hh (by constructor <;> norm_num) (by norm_num),
    test_atom hl hh (by constructor <;> norm_num) (by norm_num)]
  norm_num

-- At full rank equal weights at i and -i give the identity. For the upper semicircle the
-- two opposite contributions cancel in the localizer despite the atom at -i being outside.
example :
    (∀ i j : Fin 2, (1 : Two) i j = (1/2 : ℂ) * Complex.I ^ i.val * conj (Complex.I ^ j.val) +
      (1/2 : ℂ) * (-Complex.I) ^ i.val * conj ((-Complex.I) ^ j.val)) ∧
      localizer 0 (1/2) (1 : Two) = 0 := by
  constructor
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply, Complex.ext_iff]
  · ext i j; fin_cases i; fin_cases j
    norm_num [localizer, Matrix.one_apply, Real.cos_pi_div_two, mul_one_div]

end ToeplitzFrequencySupportTest
