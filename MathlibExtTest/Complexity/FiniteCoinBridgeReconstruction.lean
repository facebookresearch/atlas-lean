/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FiniteCoinBridgeReconstruction
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MathlibExt.Probability Finset
open scoped BigOperators

example (q : ℕ → ℕ → ℝ) (ok : ∀ s<2,∀ k≤s,q s k∈Set.Ioo (0:ℝ) 1)
    (bad : q 0 0*(1-q 1 1)≠(1-q 0 0)*q 1 0) :
    let W := fun (h : ℕ → ℝ) s k => ∑ j∈range (2-s+1),((2-s).choose j:ℝ)*h (k+j)
    ¬∃ h,(∀ k≤2,0<h k) ∧ W h 0 0=1 ∧ ∀ s<2,∀ k≤s,q s k=W h (s+1) (k+1)/W h s k := by
  intro W; rintro ⟨h,pos,unit,fit⟩
  have law := (finite_coin_bridge_reconstruction 2 q ok).1.mpr ⟨h,⟨pos,unit⟩,fit⟩
  exact bad (law 0 (by decide) 0 le_rfl)
