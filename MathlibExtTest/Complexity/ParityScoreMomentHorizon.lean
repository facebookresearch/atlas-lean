/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ParityScoreMomentHorizon
import Mathlib.Tactic

open BooleanCube Finset
open scoped BigOperators

example {n m : ℕ} (A : Fin m → Finset (Fin n)) (w : Fin m → ℝ) (pos : ∀ i,0<w i)
    (i : Fin m) (zero : A i=∅) :
    (𝔼 x : BoolCube m, (∑ j,w j*cubeVal (x j))^1) <
      𝔼 x : BoolCube n, (∑ j,w j*cubeChi n (A j) x)^1 := by
  have h := parity_score_moment_horizon A w pos 1
  apply (h.1 1).lt_of_ne; intro eq
  have all : ∀ j≤1, (𝔼 x : BoolCube n,(∑ l,w l*cubeChi n (A l) x)^j)=
      𝔼 x : BoolCube m,(∑ l,w l*cubeVal (x l))^j := by
    intro j hj; interval_cases j
    · simp
    · exact eq.symm
  obtain ⟨x,hx⟩ := h.2.mp all {i} (singleton_nonempty i) (by simp)
  simp [zero] at hx
