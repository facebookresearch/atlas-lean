/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.SymmetricChannelDegradation

open InformationTheory Finset

-- Uninformative rows are included: the extracted bit-flip channel has crossover one half.
example {Y : Type*} [Fintype Y] (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (pn : ∑ y, p y = 1) :
    ∃ t : Y → ℝ, (∀ y, t y ∈ Set.Icc 0 1) ∧ (∑ y, p y * t y) = 1 / 2 ∧
      (∑ y, p y * (1 - t y)) = 1 / 2 := by
  simpa using (symmetric_channel_degradation p p hp hp pn pn (Equiv.refl Y)
    (fun _ => rfl) (fun _ => rfl)).2.1
