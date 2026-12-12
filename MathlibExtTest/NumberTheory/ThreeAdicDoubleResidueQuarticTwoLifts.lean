/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThreeAdicDoubleResidueQuarticTwoLifts

open MetaMathlibExt PadicInt

example : ∃ x : ℤ_[3], toZModPow 2 x = 5 ∧ x^4-7*x^3+2*x^2+2*x+1 = 0 := by
  obtain ⟨a,b,_,_,hb,H⟩ := three_adic_double_residue_quartic_two_lifts
  exact ⟨b,hb,(H b).mpr (Or.inr rfl)⟩
