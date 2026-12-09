/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Order.PartialSups
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.HittingTime
public import MathlibExt.Probability.SimpleRandomWalkMaximum

@[expose] public section

namespace ProbabilityTheory.SimpleRandomWalkMaximum

open MeasureTheory

/-- The running maximum `Mₙ = max_{0 ≤ k ≤ n} Sₖ`, including time zero. -/
def runningMaximum {Ω : Type*} (X : ℕ → Ω → ℤ) (n : ℕ) (ω : Ω) : ℤ :=
  partialSups (fun k => walkPosition X k ω) n

/-- First passage to a positive integer level, with value `⊤` if the level is never reached. -/
noncomputable def firstPassageTime {Ω : Type*} (X : ℕ → Ω → ℤ)
    (a : {z : ℤ // 0 < z}) : Ω → WithTop ℕ :=
  hittingAfter (walkPosition X) {a.1} 0

end ProbabilityTheory.SimpleRandomWalkMaximum
