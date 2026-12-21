/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.BordaWithdrawalMargin
import Mathlib.Tactic

open MathlibExt.GameTheory.BordaWithdrawalMargin

-- In one ballot a third candidate sits between the finalists; removing it halves the margin.
example : let w := fun _ : Fin 1 => (1 : ℝ); let a := fun _ : Fin 1 => 0
    let b := fun _ : Fin 1 => 2; let r := fun (_ : Fin 1) (_ : Fin 1) => 1
    score w a b r Finset.univ - score w b a r Finset.univ = 2 ∧
      score w a b r ∅-score w b a r ∅ = 1 := by norm_num [score]
