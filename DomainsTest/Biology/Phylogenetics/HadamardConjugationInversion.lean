/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.HadamardConjugationInversion

/-! A singleton split affects only its descendant; the cyclic kernels differ off the diagonal. -/

open Phylogenetics.GroupBased

example (g : ZMod 3) : splitShift ({0} : Finset (Fin 2)) g 0 = g ∧
    splitShift ({0} : Finset (Fin 2)) g 1 = 0 := by simp [splitShift]

example (a b : ℝ) : ternaryKernel a b 0 = -((a : ℂ) + b) ∧
    ternaryKernel a b 1 = (a : ℂ) ∧ ternaryKernel a b 2 = (b : ℂ) := by
  simp [ternaryKernel, show (2 : ZMod 3) ≠ 1 by decide, show (2 : ZMod 3) ≠ 0 by decide]

-- Strictly positive time does not ensure identifiability even on a single three-state edge.
example : ∃ a b c d : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    ternaryKernel a b ≠ ternaryKernel c d ∧
    NormedSpace.exp (Matrix.circulant (ternaryKernel a b)) =
      NormedSpace.exp (Matrix.circulant (ternaryKernel c d)) := by
  obtain ⟨ht, hn, he, -⟩ := ternary_rate_collision
  exact ⟨_, _, _, _, mul_pos (by norm_num) ht, ht, mul_pos (by norm_num) ht,
    mul_pos (by norm_num) ht, hn, he⟩
