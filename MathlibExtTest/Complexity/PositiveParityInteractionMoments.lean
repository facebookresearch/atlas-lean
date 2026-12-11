/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PositiveParityInteractionMoments
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n k : ℕ} (A : Fin k → Finset (Fin n)) (t : Fin k → ℝ) (h : ∀ i, t i∈Set.Icc (0:ℝ) 1)
    (i : Fin k) (pos : 0<t i) :
    let W := fun x : BoolCube n => ∏ j,(1+t j*cubeChi n (A j) x)
    0 < 𝔼 x,(W x/(𝔼 y,W y))*cubeChi n (A i) x := by
  intro W; obtain ⟨eq,_,iff⟩ := (positive_parity_interaction_moments A t h).2.2.2 (A i)
  rw [eq]; apply iff.mpr; exact ⟨{i},by simp,by simpa using pos⟩
