/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ParityCorrelationProjection
import Mathlib.Tactic

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) :
    let C := boolFourierCoeff n f
    (∑ S, max (C S) 0)=1 → ∀ k : ℝ, (∑ S, max (C S-k) 0)=1 → k=0 := by
  intro C mass k hk
  obtain ⟨t,_,uniq,_⟩ := parity_correlation_projection f
  have et := (uniq 0).mp (by simpa [C] using mass)
  exact ((uniq k).mp hk).trans et.symm
