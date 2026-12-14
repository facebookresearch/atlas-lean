/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.RecordTimes
import MathlibExt.Probability.Distributions.GaussianCdf
import Mathlib.Probability.Independence.InfinitePi

open ProbabilityTheory MeasureTheory

-- A first observation is always a record; tying a previous observation is not.
example {Ω : Type*} (X : ℕ → Ω → ℝ) : upperRecord X 0 = Set.univ := by
  ext ω
  simp [upperRecord]

example : upperRecord (fun _ (_ : Unit) ↦ (3 : ℝ)) 1 = ∅ := by
  ext ω
  simp [upperRecord]

-- Under an actual i.i.d. Gaussian law the second and third observations are both records
-- with probability (1/2)(1/3).
example : (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1).real
    (upperRecord (fun i (ω : ℕ → ℝ) ↦ ω i) 1 ∩ upperRecord (fun i ω ↦ ω i) 2) = 1 / 6 := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
  let X (i : ℕ) (ω : ℕ → ℝ) := ω i
  have hm (i : ℕ) : MeasurePreserving (X i) P (gaussianReal 0 1) :=
    measurePreserving_eval_infinitePi _ _
  have hi : iIndepFun X P := iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  obtain ⟨hA, hp⟩ := iIndepSet_upperRecord_and_probability hm hi
    (continuous_cdf_gaussianReal 0 one_ne_zero)
  have h := hA.meas_biInter ({1, 2} : Finset ℕ)
  have h' := congrArg ENNReal.toReal h
  change P.real (upperRecord X 1 ∩ upperRecord X 2) = _
  norm_num [ENNReal.toReal_mul, ← measureReal_def, hp] at h'
  exact h'
