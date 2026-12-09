/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Physiology.BiphasicTissueHomeostasis
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.NormNum

/-! # Tests for the biphasic tissue-homeostasis circuit -/

namespace DomainsTest.Biology.Physiology.BiphasicTissueHomeostasis

open Domains.Biology.Physiology.BiphasicTissueHomeostasis

-- The monophasic net growth vanishes at `y = 5`.
example : netGrowth monophasicRates.1 monophasicRates.2 5 = 0 := by
  norm_num [netGrowth, monophasicRates]

-- The constant pair `Z = 5`, `y = 5` solves the monophasic Figure 1 circuit on `[0, 1]`.
example : (tissueHomeostasisCircuit monophasicRates.1 monophasicRates.2
    figureOneParameters.1 figureOneParameters.2).1 1 (fun _ => 5) (fun _ => 5) := by
  refine ⟨by norm_num [figureOneParameters], by norm_num [figureOneParameters], by norm_num,
    by norm_num, by norm_num, fun t _ => ⟨by norm_num, by norm_num, ?_, ?_⟩⟩
  · have h : (5 : ℝ) * netGrowth monophasicRates.1 monophasicRates.2 5 = 0 := by
      norm_num [netGrowth, monophasicRates]
    rw [h]
    exact hasDerivWithinAt_const t (Set.Icc 0 1) (5 : ℝ)
  · have h : figureOneParameters.2 * (figureOneParameters.1 - 5 * 5) = (0 : ℝ) := by
      norm_num [figureOneParameters]
    rw [h]
    exact hasDerivWithinAt_const t (Set.Icc 0 1) (5 : ℝ)

end DomainsTest.Biology.Physiology.BiphasicTissueHomeostasis
