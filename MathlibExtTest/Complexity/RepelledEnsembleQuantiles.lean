/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RepelledEnsembleQuantiles
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (w y : Bool → ℝ) (pos : ∀ i,0<w i) (one : (∑ i,w i)=1) (B : ℝ) :
    ∃ z : ℕ → ℝ,z 0≤z 1 ∧ (∑ i∈range 2,∑ a,w a*|z i-y a|)-
      3/(2*(2:ℝ))*(∑ i∈range 2,∑ j∈range 2,|z i-z j|)<B := by
  obtain ⟨z,sorted,low⟩ := (repelled_ensemble_quantiles w y pos one 2 (by decide) 3 (by norm_num)).2
    (by norm_num) B
  exact ⟨z,sorted 0 1 (by decide) (by decide),low⟩
