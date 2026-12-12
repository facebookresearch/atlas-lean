/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Asymptotics.SecondOrderExpansion
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for second-order expansions of real functions

The function `1 + x` has the exact expansion `1 + (x - 0) · 1` at `0`, and the rules give:

* `(1 + x)⁻¹ = 1 - x + O(x²)`;
* `(1 + x)³ = 1 + 3x + O(x²)`;
* `(1 + x)(1 - x) = 1 + O(x²)`, with first-order coefficient `1 · (-1) + 1 · 1 = 0`;
* `1 + (1 + x) + (1 + x)² = 3 + 3x + O(x²)`;
* the expansion of `(1 + x)⁻¹` gives its derivative `-1` at `0`.
-/

namespace MathlibExtTest.Analysis.Asymptotics.SecondOrderExpansion

open Filter Topology _root_.Asymptotics

-- The exact expansion of `1 + x` at `0`.
private theorem onePlus : (fun x : ℝ => (1 + x) - 1 - (x - 0) * 1) =O[𝓝 0] fun x => (x - 0) ^ 2 :=
  (isBigO_zero (fun x : ℝ => (x - 0) ^ 2) (𝓝 0)).congr_left fun x => by ring

private theorem oneMinus :
    (fun x : ℝ => (1 - x) - 1 - (x - 0) * (-1)) =O[𝓝 0] fun x => (x - 0) ^ 2 :=
  (isBigO_zero (fun x : ℝ => (x - 0) ^ 2) (𝓝 0)).congr_left fun x => by ring

example : (fun x : ℝ => (1 + x)⁻¹ - 1 - x * (-1)) =O[𝓝 0] fun x => x ^ 2 := by
  simpa using isBigO_inv_sub_sub_sq onePlus one_ne_zero

example : (fun x : ℝ => (1 + x) ^ 3 - 1 - x * 3) =O[𝓝 0] fun x => x ^ 2 := by
  have := isBigO_pow_sub_sub_sq onePlus 3
  norm_num at this
  exact this

example : (fun x : ℝ => (1 + x) * (1 - x) - 1) =O[𝓝 0] fun x => x ^ 2 := by
  have := isBigO_mul_sub_sub_sq onePlus oneMinus
  norm_num at this
  exact this

example : (fun x : ℝ => ∑ k ∈ Finset.range 3, (1 + x) ^ k - 3 - x * 3) =O[𝓝 0]
    fun x => x ^ 2 := by
  have := isBigO_sum_sub_sub_sq (Finset.range 3) (f := fun k x => (1 + x) ^ k)
    (a := fun k => (1 : ℝ) ^ k) (b := fun k => (k : ℝ) * 1 ^ (k - 1) * 1)
    fun k _ => isBigO_pow_sub_sub_sq onePlus k
  norm_num [Finset.sum_range_succ] at this ⊢
  exact this

example : HasDerivAt (fun x : ℝ => (1 + x)⁻¹) (-1) 0 := by
  have := (hasDerivAt_of_isBigO_sub_sub_sq (isBigO_inv_sub_sub_sq onePlus one_ne_zero)).2
  norm_num at this
  exact this

end MathlibExtTest.Analysis.Asymptotics.SecondOrderExpansion
