/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshBandAbsoluteDecoding
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (A : Finset (BoolCube n)) (B : Finset (Finset (Fin n))) (h : BoolCube n → ℝ)
    (heavy : (∑ x,|h x|)≤2*∑ x∈A,|h x|) :
    ∃ e : BoolCube n → ℝ, (∀ x,x∉A → e x=0) ∧ (∑ x,|h x-e x|)≤∑ x,|e x| := by
  obtain ⟨e,supp,eq⟩ := ((walsh_band_absolute_decoding A B).1 h).1
  refine ⟨e,supp,?_⟩
  change (∑ x,|h x-e x|)-(∑ x,|0-e x|)=(∑ x,|h x|)-2*∑ x∈A,|h x| at eq
  simp only [zero_sub,abs_neg] at eq; linarith
