/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.IndirectResponse

/-! Tests for the Dayneka–Garg–Jusko indirect-response definitions, as an importing client:
the drug factors at zero concentration, the baseline, and the four right-hand sides there. -/

namespace DomainsTest.Biology.Biophysics.IndirectResponse

open Domains.Biology.Biophysics.IndirectResponse MathlibExt.Biology.Biophysics.Pharmacodynamics

/-- At zero concentration the inhibitory factor is one. -/
private theorem inhibFactor_zero {Imax IC50 γ : ℝ} (hγ : γ ≠ 0) :
    inhibFactor Imax IC50 γ 0 = 1 := by
  rw [inhibFactor, response_eq, Real.zero_rpow hγ]
  simp

/-- At zero concentration the stimulatory factor is one. -/
private theorem stimFactor_zero {Smax SC50 γ : ℝ} (hγ : γ ≠ 0) :
    stimFactor Smax SC50 γ 0 = 1 := by
  rw [stimFactor, response_eq, Real.zero_rpow hγ]
  simp

example : inhibFactor (1 / 2) 3 2 0 = 1 := inhibFactor_zero two_ne_zero

example : stimFactor 4 3 2 0 = 1 := stimFactor_zero two_ne_zero

/-- The baseline is the ratio of the production and loss rates. -/
example : baseline 6 2 = 3 := by norm_num [baseline]

/-- With no drug, each model's right-hand side is `kin - kout * R`. -/
example {kin kout IC50 SC50 γ Imax Smax R : ℝ} (hγ : γ ≠ 0) :
    modelRHS .I kin kout IC50 SC50 γ Imax Smax 0 R = kin - kout * R ∧
      modelRHS .II kin kout IC50 SC50 γ Imax Smax 0 R = kin - kout * R ∧
      modelRHS .III kin kout IC50 SC50 γ Imax Smax 0 R = kin - kout * R ∧
      modelRHS .IV kin kout IC50 SC50 γ Imax Smax 0 R = kin - kout * R := by
  simp [modelRHS, inhibFactor_zero hγ, stimFactor_zero hγ]

end DomainsTest.Biology.Biophysics.IndirectResponse
