/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Basic
import MathlibExt.Analysis.ODE.CompactSupportGlobal

/-! # A global solution test for the zero field -/

example (x : ℝ) : ∃ z : ℝ → ℝ, z 0 = x ∧ ∀ t, HasDerivAt z 0 t :=
  ODE.exists_global_of_compactSupport (f := fun _ ↦ 0) contDiff_const
    (by simp [HasCompactSupport]) x
