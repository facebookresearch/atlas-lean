/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SharedChannelSelectorMemory
import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped BigOperators ENNReal

namespace SharedChannelSelectorTest

private noncomputable def W (s x : Bool) : PMF Bool :=
  if s then PMF.uniformFintype Bool else PMF.pure x

example :
    ∃ a : Bool, ¬ ∃ u v : PMF Bool, ∀ b c : Bool,
      (∑ s : Bool, (PMF.uniformFintype Bool s).toReal *
        (((W s a) b).toReal * ((W s a) c).toReal)) =
          (u b).toReal * (v c).toReal := by
  classical
  let π := PMF.uniformFintype Bool
  have h := InformationTheory.shared_channel_selector_memory π W
  by_contra! hall
  have hactive := h.2.2.2.2.mp (by
    intro a
    obtain ⟨u, v, huv⟩ := hall a
    refine ⟨u, v, fun b c => ?_⟩
    simpa [π, Fin.prod_univ_two] using huv b c)
  have hp (s : Bool) : π s ≠ 0 := by
    simp [π, PMF.uniformFintype_apply]
  have heq : W false = W true := (hactive false (hp false)).trans (hactive true (hp true)).symm
  have hmass := congrArg (fun f : Bool → PMF Bool => ((f true) false).toReal) heq
  norm_num [W, PMF.pure_apply, PMF.uniformFintype_apply, ENNReal.toReal_inv] at hmass


end SharedChannelSelectorTest
