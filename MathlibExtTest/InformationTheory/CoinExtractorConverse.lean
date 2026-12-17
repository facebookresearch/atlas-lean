/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.CoinExtractorConverse

open InformationTheory.CoinExtraction

-- Emitting no bits is fair conditional on length and has rate zero, even on fair inputs.
example : UniformGivenLength (PMF.pure ([] : List Bool)) := by
  intro u v h
  cases u <;> cases v <;> simp_all [PMF.pure_apply]

example (p : PMF Bool) (n : ℕ) :
    (p.iidTuple n).expect (fun _ ↦ (([] : List Bool).length : ℝ)) = 0 := by
  simp [PMF.expect_const]
