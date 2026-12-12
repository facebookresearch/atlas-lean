/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.StaleReadPoleAmbiguity
import Mathlib.Tactic

open Set InformationTheory

-- A persistent source and a slow recorder are indistinguishable even with all lags.
example :
    let C : ℝ → ℝ → ℕ → ℝ := fun a b => Nat.rec 1 (fun k z => b*z+(1-b)^2*a^(k+1)/(1-a*b))
    ∀ k,C (1/2) (1/4) k=C (1/4) (1/2) k := by
  intro C
  have h := (stale_read_pole_ambiguity (1/4) (1/2) (by constructor <;> norm_num)
    (by constructor <;> norm_num)).2.2.2 (1/2) (1/4) (by constructor <;> norm_num)
    (by constructor <;> norm_num)
  exact h.mpr (Or.inr ⟨rfl,rfl⟩)
