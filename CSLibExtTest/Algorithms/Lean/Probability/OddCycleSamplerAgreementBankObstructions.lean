/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.OddCycleSamplerAgreementBankObstructions
public meta import CSLibExt.Algorithms.Lean.Probability.OddCycleSamplerAgreementBankObstructions

import Mathlib.Tactic
open RingCouplings Finset

example : ¬∃ L R, bank 2 7 (fun _ => 3) (fun _ => 3) L R ∧
    ∀ i, 3 ≤ (L i ∩ R i).card := by
  rw [criterion 2 7 (by decide) (by decide) _ _ (fun _ => 3) (by decide) (by decide)]
  decide
