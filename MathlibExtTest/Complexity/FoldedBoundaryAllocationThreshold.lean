/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FoldedBoundaryAllocationThreshold
import Mathlib.Tactic

-- Distribute five actual independent ticks, the first two calibrated 2:1.
-- The two possible boundary rosters differ before folding, but generate
-- the same counts for every unordered pair of final lengths.
example :
    let step := fun (u v : ℕ) (xs : List (ℕ × ℕ)) =>
      xs.flatMap fun e => [(e.1,e.2*u),(e.1+1,e.2*v)]
    let base := step 1 2 (step 1 2 [(0,1)])
    let p := step 2 1 base; let q := step 1 2 base
    let mix := fun xs => step 2 1 (step 2 1 xs)
    let mass := fun (xs : List (ℕ × ℕ)) (k : ℕ) => (xs.map fun e => if e.1=k then e.2 else 0).sum
    mass p 0≠mass q 0 ∧ ∀ k : Fin 6,
      mass (mix p) k.val+mass (mix p) (5-k.val)=mass (mix q) k.val+mass (mix q) (5-k.val) := by
  intro step base p q mix mass; refine ⟨by decide,?_⟩; intro k; fin_cases k <;> decide
