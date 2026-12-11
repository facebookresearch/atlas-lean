/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.QuadraticOrbitEscape
public meta import MathlibExt.Complexity.QuadraticOrbitEscape

import Mathlib.Tactic
open QuadraticEscape
example : orbit (-2) 4 = 2 := by norm_num [orbit]
example : orbit 1 3 = 5 := by norm_num [orbit]
example : ∀ B : ℝ, ∃ k, B < ‖orbit (1:ℂ) k‖ := (unbounded_iff _).2 ⟨3,by norm_num [orbit]⟩
