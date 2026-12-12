/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SelectedScoreVarianceMaximum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

open Set

example {I : Type*} [Fintype I] (z c : I → ℝ) (pos : ∀ i,0≤c i) (room : 1≤∑ i,c i) :
    ∃ p : I → ℝ, (∀ i,p i∈Icc 0 (c i)) ∧ (∑ i,p i)=1 ∧ ∀ i j,
      0<p i → p j<c j → (z j-(∑ s,p s*z s))^2≤(z i-(∑ s,p s*z s))^2 := by
  obtain ⟨⟨p,best⟩,all⟩ := selected_score_variance_maximum z c pos room
  exact ⟨p,best.1.1,best.1.2,((all p best.1).1).mp best⟩
