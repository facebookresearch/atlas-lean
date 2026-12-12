/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.EvenParityBondInverse
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] [DecidableEq I] (size : 3 ≤ Fintype.card I)
    (u v : I → ℝ) (pu : ∀ i, 0 < u i) (pv : ∀ i, 0 < v i) (diff : u ≠ v) :
    let F := (univ : Finset (Finset I)).filter (fun S => Even S.card)
    let m := fun (w : I → ℝ) i => ∑ S ∈ F with i ∈ S,
      (∏ j ∈ S, w j) / (∑ T ∈ F, ∏ j ∈ T, w j)
    0 < ∑ i, (m u i - m v i) * (Real.log (u i) - Real.log (v i)) := by
  intro mF m
  obtain ⟨e, nn, zero, _⟩ := even_parity_bond_inverse size u v pu pv
  rw [←e]; exact nn.lt_of_ne (Ne.symm fun h => diff (zero.mp h))
