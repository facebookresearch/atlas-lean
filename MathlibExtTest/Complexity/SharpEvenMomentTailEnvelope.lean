/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SharpEvenMomentTailEnvelope
import Mathlib.Tactic.NormNum

open MathlibExt.Complexity Finset
open scoped BigOperators

example {I : Type} [Fintype I] (p y : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hy : ∀ i, 0 ≤ y i)
    (mass : ∑ i, p i = 1) (mean : ∑ i, p i*y i = 1) (second : ∑ i, p i*(y i)^2 ≤ 2) :
    (∑ i, p i*(if 3 ≤ y i then 1 else 0)) ≤ 1/5 := by
  have h := (sharp_even_moment_tail_envelope 2 3 (by norm_num) (by norm_num)).1
    p y hp hy mass mean second
  norm_num at h ⊢; exact h

example : ∃ a : ℝ, 0 ≤ a ∧ a < 2 ∧ 1/2*2+(1-1/2)*a=1 := by
  obtain ⟨a,ha,lt,_,_,e,_⟩ :=
    (sharp_even_moment_tail_envelope 3 2 (by norm_num) (by norm_num)).2
  exact ⟨a,ha,lt,by norm_num at e ⊢; exact e⟩
