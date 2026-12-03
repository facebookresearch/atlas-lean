/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Physics.QuantumMechanics.TightBindingImpurityChain
import Mathlib.Tactic.NormNum

open Complex Set
open Domains.Physics.QuantumMechanics.TightBindingImpurityChain

-- Impurity shift acts only at site 0.
example : tightBindingHamiltonian 3 2 5 (fun _ => (1 : ℂ)) 0 = (4 : ℂ) := by
  simp [tightBindingHamiltonian]
  norm_num

example : tightBindingHamiltonian 3 2 5 (fun _ => (1 : ℂ)) 1 = (-1 : ℂ) := by
  simp [tightBindingHamiltonian]
  norm_num

-- Exercise the proved operator, plane-wave, and energy-band theorem on concrete parameters.
example :
    ∃ T : lp (fun _ : ℤ => ℂ) 2 →L[ℂ] lp (fun _ : ℤ => ℂ) 2,
      (∀ a : lp (fun _ : ℤ => ℂ) 2, ⇑(T a) = tightBindingHamiltonian 3 2 (-5) ⇑a) ∧
      IsSelfAdjoint T ∧
      ‖T - ((3 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _‖ ≤ 9 := by
  obtain ⟨T, hT, hsa, hnorm⟩ := (tightBinding_impurityChain (E₀ := 3) (A := 2) (by norm_num)).1 (-5)
  norm_num at hnorm
  exact ⟨T, hT, hsa, hnorm⟩

example :
    tightBindingHamiltonian 3 2 0 (fun _ : ℤ => (1 : ℂ)) = (-1 : ℂ) • (fun _ : ℤ => (1 : ℂ)) := by
  have h := (tightBinding_impurityChain (E₀ := 3) (A := 2) (by norm_num)).2.1 1 0 (by norm_num)
  norm_num [Real.cos_zero] at h
  simpa [neg_one_smul] using h

example : Set.range (fun k : ℝ => 3 - 4 * Real.cos k) = Icc (-1) 7 := by
  have h := (tightBinding_impurityChain (E₀ := 3) (A := 2) (by norm_num)).2.2 1 (by norm_num)
  norm_num at h
  exact h
