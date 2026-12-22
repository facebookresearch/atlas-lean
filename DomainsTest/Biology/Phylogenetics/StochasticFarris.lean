/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.StochasticFarris
import Mathlib.Tactic.NormNum

open Domains.Biology.Phylogenetics.StochasticFarris
open MathlibExt.Biology.Phylogenetics.JukesCantor

-- The transform is genuinely modulo four, including wraparound.
example : addNoise (m := 1) (k := 1) (n := 1) (fun _ _ _ => 3) (fun _ _ _ => 2)
    0 0 0 = 1 := by decide

-- An anchor leaf is never changed by the transform's noise distribution.
example (height : Fin 3 → ℝ) : incrementMass (offset height 1 1) 2 = 0 := by
  rw [incrementMass_anchor]
  simp

-- At length zero, concatenating the extra leaf edge is just ordinary Jukes–Cantor.
example (ℓ : ℝ) (i j : Fin 4) :
    (∑ a, jcProb 1 0 i a * incrementMass ℓ (j - a)) = jcProb 1 ℓ i j := by
  simpa only [zero_add] using append_transition 0 ℓ i j
