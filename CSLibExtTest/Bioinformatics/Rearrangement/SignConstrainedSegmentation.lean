/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Rearrangement.SignConstrainedSegmentation
import Mathlib.Basic.Sign.Defs

/-! # Clients of the sign-constrained two-scan algorithm -/

open Cslib.Bioinformatics.Rearrangement.SignConstrainedSegmentation
open MathlibExt.Probability.Statistics.SignConstrainedSegmentation

namespace CSLibExtTest.Bioinformatics.Rearrangement.SignConstrainedSegmentation

/-- A source-coded sample as a finite vector: this statement needs no hypothesis `n > 0`.
Extending past the last observation is only an indexing convention. -/
example {n : ℕ} (observations : Fin n → SignType) :
    let x := fun i => if h : i < n then ((observations ⟨i, h⟩ : SignType) : ℝ) else 0
    let (a, b) := (scanCuts x n).ret
    a ≤ b ∧ b ≤ n ∧ ∀ u v, u ≤ v → v ≤ n → loss x n a b ≤ loss x n u v := by
  dsimp only
  obtain ⟨hab, hbn, _, _, hmin⟩ := scanCuts_spec _ n
  exact ⟨hab, hbn, hmin⟩

private def separated : ℕ → ℚ
  | 0 => 1
  | 2 => -1
  | _ => 0

-- Compute both the returned cuts and their indexed-read cost using exact rational arithmetic.
private def result (x : ℕ → ℚ) (n : ℕ) : (ℕ × ℕ) × ℕ :=
  let t := scanCuts x n
  (t.ret, t.time)

example : result separated 3 = ((1, 2), 6) := by decide +kernel
example : result (fun _ => 0) 0 = ((0, 0), 0) := by decide +kernel
example : result (fun _ => 0) 4 = ((0, 4), 8) := by decide +kernel
example : result (fun _ => 1) 3 = ((3, 3), 6) := by decide +kernel
example : result (fun _ => -1) 3 = ((0, 0), 6) := by decide +kernel

-- Positive prefix scores tie at lengths one and four: retain the earlier cut.
example : result (fun i => if i = 0 ∨ i = 3 then 1 else 0) 4 = ((1, 4), 8) := by decide +kernel

-- A fractional observation must not be truncated before either sign comparison.
private def fractional : ℕ → ℚ := fun i => if i = 0 then 1 / 3 else -1 / 2

example : result fractional 2 = ((1, 1), 4) := by decide +kernel

-- The noncomputable real client need not evaluate any real comparison to obtain these cuts.
example : (scanCuts (fun i => (fractional i : ℝ)) 2).ret = (1, 1) := by
  rw [scanCuts_ratCast]
  decide +kernel

-- This applies to the cuts returned by *rational* arithmetic for any input, not just fixtures.
example (x : ℕ → ℚ) (n u v : ℕ) (hu : u ≤ v) (hv : v ≤ n) :
    let y := fun i => (x i : ℝ)
    let (a, b) := (scanCuts x n).ret
    loss y n a b ≤ loss y n u v := (scanCuts_rat_minimal x n).2.2 u v hu hv

end CSLibExtTest.Bioinformatics.Rearrangement.SignConstrainedSegmentation
