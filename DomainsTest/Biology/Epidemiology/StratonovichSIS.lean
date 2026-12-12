/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.StratonovichSISSpectrum
import Mathlib.Tactic.NormNum

/-! Regression tests for the odds substitution and the strict discrete spectral cutoff. -/

namespace DomainsTest.Biology.Epidemiology.StratonovichSIS

open Domains.Biology.Epidemiology.StratonovichSIS

private noncomputable def p : Params := ⟨1, 2, 1 / 2, 1 / 2, 1⟩

example : scaledOdds p (1 / 2) = 2 := by norm_num [scaledOdds, cbar, removal, p]

example : oddsJacobian p (1 / 2) = 8 := by norm_num [oddsJacobian, cbar, removal, p]

example : fromScaledOdds p 2 = 1 / 2 := by norm_num [fromScaledOdds, cbar, removal, p]

example : 0 ∈ discreteIndices p := by
  rw [mem_discreteIndices]
  norm_num [abar, removal, p]

example : 1 ∉ discreteIndices p := by
  rw [mem_discreteIndices]
  norm_num [abar, removal, p]

example : continuousRate p 0 = 1 / 2 := by
  norm_num [continuousRate, abar, removal, p]

end DomainsTest.Biology.Epidemiology.StratonovichSIS
