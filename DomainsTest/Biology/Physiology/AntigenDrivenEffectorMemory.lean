/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.AntigenDrivenEffectorMemory

/-!
# Tests of the antigen-driven effector-memory T-cell model

Without pathogen the pathogen rate vanishes and effectors only contract, and a solution starts
with the prescribed effector abundance and no memory cells.
-/

namespace DomainsTest.Biology.Physiology.AntigenDrivenEffectorMemory

open WantedExt.Biology.AntigenDrivenEffectorMemoryWanted

example (rP kP rho KP dE fM dM E M : ℝ) :
    effectorMemoryRates rP kP rho KP dE fM dM 0 E M =
      (0, -(dE + fM) * E, fM * E - dM * M) := by
  simp only [effectorMemoryRates, mul_zero, sub_zero, zero_div, zero_mul, zero_sub, neg_mul]

example (rP kP rho KP dE fM dM E₀ : ℝ)
    (hrP : 0 < rP) (hkP : 0 < kP) (hrho : 0 < rho) (hKP : 0 < KP)
    (hdE : 0 < dE) (hfM : 0 ≤ fM) (hdM : 0 ≤ dM) (hE₀ : 0 < E₀) (P E M : ℝ → ℝ)
    (h : (antigen_driven_effector_memory rP kP rho KP dE fM dM E₀
      hrP hkP hrho hKP hdE hfM hdM hE₀).1 P E M) :
    E 0 = E₀ ∧ M 0 = 0 :=
  let h' := ((antigen_driven_effector_memory rP kP rho KP dE fM dM E₀
      hrP hkP hrho hKP hdE hfM hdM hE₀).2 P E M).mp h
  ⟨h'.1.2.1, h'.1.2.2⟩

end DomainsTest.Biology.Physiology.AntigenDrivenEffectorMemory
