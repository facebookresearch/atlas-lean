/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RecaptureLikelihoodPlateau
import Mathlib.Tactic

open InformationTheory

-- Four first-list-only, three second-list-only and two common records yield a tie:
-- the unseen population is estimated as five or six, but not seven.
example : let L := fun k : ℕ => (Nat.choose 6 2:ℝ)*(Nat.choose (3+k) 3:ℝ)/
      (Nat.choose (9+k) 5:ℝ)
    (∀ j,L j≤L 5) ∧ (∀ j,L j≤L 6) ∧ ¬(∀ j,L j≤L 7) := by
  intro L
  have h := (recapture_likelihood_plateau 4 3 2).2.1
  exact ⟨(h 5).2 (by decide),(h 6).2 (by decide),fun e => (by decide :
    ¬(2*7≤4*3 ∧ 4*3≤2*(7+1))) ((h 7).1 e)⟩
