/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HarmonicStabilityClock
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (s : ℝ) (hs : s∈Set.Ioo (0:ℝ) 1) (b : Fin 4 → ℝ) (b2 : 0<b 2) (b3 : 0<b 3) :
    let a : Fin 4 → ℝ := ![0,0,1/3,2/3]
    (∀ k≤7,(∑ j,a j*(((1/2:ℝ)^j.val)^k))=∑ j,b j*((s^j.val)^k)) → s=1/2 ∧ b=a := by
  intro a eq
  have th := (harmonic_stability_clock 3 a b (1/2) s (by constructor <;> norm_num) hs
    ⟨2,by norm_num [a],by norm_num [a]⟩ ⟨2,b2,b3⟩).mp eq
  exact ⟨th.1.symm,th.2.symm⟩

example (k : ℕ) : ((1/2:ℝ)^2)^k=((1/4:ℝ)^1)^k ∧ (1/2:ℝ)≠1/4 := by norm_num
