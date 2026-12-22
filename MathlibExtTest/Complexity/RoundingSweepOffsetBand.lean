/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RoundingSweepOffsetBand
import Mathlib.Tactic

-- On a grid of 120 equally likely thresholds, count shared and private
-- threshold disagreements directly. Two different offsets and sharing weights
-- give the same two signed changes while their absolute baselines differ.
open Finset
open scoped BigOperators
example :
    let d := fun (j k : ℕ) (w : ℚ) =>
      w*((max j k-min j k : ℕ) : ℚ)/120+
        (1-w)*((j*(120-k)+(120-j)*k : ℕ) : ℚ)/120^2
    let read := fun j m w => (d j (j+m) w-d j j w, d j (j-m) w-d j j w)
    ∃ j₁ m₁ w₁ j₂ m₂ w₂,0<m₁ ∧ m₁<j₁ ∧ j₁+m₁<120 ∧ 0<m₂ ∧ m₂<j₂ ∧ j₂+m₂<120 ∧
      0<w₁ ∧ w₁<1 ∧ 0<w₂ ∧ w₂<1 ∧ m₁<m₂ ∧
      read j₁ m₁ w₁=read j₂ m₂ w₂ ∧ d j₁ j₁ w₁≠d j₂ j₂ w₂ := by
  exact ⟨30,18,1/3,40,24,1/4,by norm_num⟩
