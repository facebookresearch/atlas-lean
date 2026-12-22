/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MixtureInformationMinimum
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example (p q : Bool → ℝ) (hp : ∀ j, 0 < p j) (hq : ∀ j, 0 < q j) (ne : p ≠ q)
    (edge : 0 ≤ ∑ j, -(q j-p j)^3/(p j)^2) :
    (∑ j,(q j-p j)^2/p j) < ∑ j,(q j-p j)^2/q j := by
  obtain ⟨pos,t,ht,left,_,_,min⟩ := mixture_information_minimum p q hp hq ne
  have eq := left.mp (by simpa using edge); subst t
  have gap := (min 1 (by simp)).1
  simp at gap pos ⊢
  linarith only [pos,gap]
