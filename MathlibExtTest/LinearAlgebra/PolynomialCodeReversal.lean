/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.PolynomialCodeReversal
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.NormNum

namespace Polynomial.CodeReversalTests

open scoped Polynomial

private abbrev K := ZMod 3
private noncomputable abbrev g : K[X] := X + 1

private theorem g_rev : g.reverse = g := by
  change (X + C (1 : K)).reverse = X + 1
  rw [reverse_add_C]; simp [reverse, add_comm]

-- This self-reciprocal generator divides an actual trinomial over a finite field.
example : g ∣ (X ^ 3 - X ^ 2 - 1 : K[X]) := by
  rw [show g = X - C (-1 : K) by simp [g], dvd_iff_isRoot, IsRoot.def]
  simp only [eval_sub, eval_pow, eval_X, eval_one]; decide

-- The code is reversible, yet no scalar other than 1 can relate g to its reciprocal.
example : ((fun v : Fin 3 → K => v ∘ Fin.rev) '' (coefficientMultipleCode 3 g : Set _) =
      coefficientMultipleCode 3 g) ∧ ¬∃ c : K, c ≠ 1 ∧ g.reverse = C c * g := by
  constructor
  · apply (reversible_coefficientMultipleCode_iff g (by simp [g]) (by simp [g])).mpr
    exact ⟨1, one_ne_zero, by simpa using g_rev⟩
  · rintro ⟨c,hc,he⟩
    rw [g_rev] at he
    have h := congrArg (fun p : K[X] => p.coeff 0) he
    exact hc (by simpa [g] using h.symm)

-- Over an infinite field the reversed code need not be the original code.
example : (fun v : Fin 4 → ℚ => v ∘ Fin.rev) ''
    (coefficientMultipleCode 4 (X + C (2 : ℚ)) : Set _) ≠
    coefficientMultipleCode 4 (X + C (2 : ℚ)) := by
  intro he
  obtain ⟨c,_,hc⟩ := (reversible_coefficientMultipleCode_iff (X + C (2 : ℚ)) (by simp)
    (by simp)).mp he
  rw [reverse_add_C] at hc
  have h := congrArg (eval (-2 : ℚ)) hc
  norm_num [reverse] at h

end Polynomial.CodeReversalTests
