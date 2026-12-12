/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ThresholdPositiveCertificateCost
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (w : Fin n → ℝ) (x : BoolCube n) (b : ℝ)
    (bad : b-(∑ i,|w i|)<0) :
    ∃ y : BoolCube n, b+(∑ i,w i*cubeVal (y i))<0 := by
  have h := (threshold_positive_certificate_cost w b x 0 (Nat.zero_le _)).1 ∅
  obtain ⟨y,_,value⟩ := h.1
  refine ⟨y,?_⟩; simpa using (value.trans_lt (by simpa using bad))
