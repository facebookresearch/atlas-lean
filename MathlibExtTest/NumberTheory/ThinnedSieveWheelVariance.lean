/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ThinnedSieveWheelVariance

open Finset

example :
    let count (u : ℕ) := ((range 7).filter (fun i ↦ (u + i).Coprime 30)).card
    let freq (k : ℕ) := ((range 30).filter (fun u ↦ count u = k)).card
    (freq 1, freq 2, freq 3) = (8, 18, 4) := by decide +kernel

example :
    let mean := (8 + 18 * 2 + 4 * 3 : ℚ) / 30
    let variance := (8 + 18 * 2 ^ 2 + 4 * 3 ^ 2 : ℚ) / 30 - mean ^ 2
    variance = 86 / 225 ∧ (1 / 4) * mean + (1 / 4) * variance = 253 / 450 := by decide +kernel
