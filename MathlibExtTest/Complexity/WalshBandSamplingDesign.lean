/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshBandSamplingDesign
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open scoped symmDiff

example {n : ℕ} (B : Finset (Finset (Fin n))) (S T : Finset (Fin n)) (hs : S ∈ B) (ht : T ∈ B)
    (st : S ≠ T) (p : BoolCube n → ℝ) (unit : (∑ x, p x) = 1) (pos : ∀ x, 0 ≤ p x)
    (bias : (∑ x, p x*cubeChi n (S ∆ T) x) ≠ 0) :
    ¬ ∀ v : Finset (Fin n) → ℝ, (∑ U ∈ B, v U^2) ≤
      ∑ x, p x*(∑ U ∈ B, v U*cubeChi n U x)^2 := by
  intro h
  have crit := (walsh_band_sampling_design B ⟨S,hs⟩ p unit pos).2.1
  exact bias (crit.mp (fun v => by simpa only [one_mul] using h v) S hs T ht st)
