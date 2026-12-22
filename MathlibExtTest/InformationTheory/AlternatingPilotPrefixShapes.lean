/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.AlternatingPilotPrefixShapes
import Mathlib.Tactic

open InformationTheory Set

-- At strength three, balanced and skew trees still take turns after arbitrarily many pairs.
example : let L:=fun (n j : ℕ) => let U:ℝ:=3^(n+j); let V:ℝ:=3^n; let T:=U+V+2
    3-2*((T+(3-1)*U)/((3+3)*T))-(T+(3-1)*V)/((3+3)*T)
    ∃ N : ℕ,∀ n≥N,2<L n 0 ∧ L n 1<2 := by
  intro L; have h:=(alternating_pilot_prefix_shapes 3 (by norm_num)).2.2.2
  have root : Real.sqrt 2<2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),sq_nonneg (Real.sqrt 2-2)]
  obtain ⟨N,ok⟩:=h.mpr ⟨by linarith,le_rfl⟩; refine ⟨N,?_⟩; intro n hn
  simpa [L] using ok n hn
