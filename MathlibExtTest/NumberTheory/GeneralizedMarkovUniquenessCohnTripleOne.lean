/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.GeneralizedMarkovUniquenessExistsUniqueMemGenCohnTree

namespace MathlibExtTest.NumberTheory.GeneralizedMarkovUniquenessCohnTripleOne

open MetaMathlibExt

-- For k = 1 and ℓ = -1, compute with the explicit matrices from Proposition 3.4.
private abbrev p : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 1; -7, 6]
private abbrev q : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 3, 4]
private abbrev r : Matrix (Fin 2) (Fin 2) ℤ := !![3, 1; 5, 2]
private abbrev s : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 6, 1]

example : IsGenMarkovTriple 1 1 1 1 := isGenMarkovTriple_one_one_one 1

example : (p 0 1, q 0 1, r 0 1) = (1, 1, 1) := by decide

example : (p.det, q.det, r.det) = (1, 1, 1) := by
  norm_num [Matrix.det_fin_two]

example : (p.trace, q.trace, r.trace) = (5, 5, 5) := by
  norm_num [Matrix.trace_fin_two]

example : p * r - s = q := by decide

-- Independently recover the other matrices when the first matrix is fixed to p.
example (Q R : Matrix (Fin 2) (Fin 2) ℤ) (hQ : Q = p * R - s)
    (hq : Q 0 1 = 1) (hr : R 0 1 = 1) (ht : R.trace = 5) (hd : R.det = 1) :
    Q = q ∧ R = r := by
  have h11 : R 1 1 = 2 := by
    rw [hQ] at hq
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two] at hq
    change -1 * R 0 1 + 1 * R 1 1 - 0 = 1 at hq
    omega
  have h00 : R 0 0 = 3 := by
    rw [Matrix.trace_fin_two, h11] at ht
    omega
  have h10 : R 1 0 = 5 := by
    rw [Matrix.det_fin_two, h00, h11, hr] at hd
    omega
  have hR : R = r := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact h00
    · exact hr
    · exact h10
    · exact h11
  refine ⟨?_, hR⟩
  rw [hQ, hR]
  decide

example : IsGenCohnTriple 1 (genCohnP1 1 (-1)) (genCohnQ1 1 (-1)) (genCohnR1 1 (-1)) 1 1 1 :=
  (isGenCohnTriple_one_iff 1).1 (-1)

example (h : IsGenCohnTriple 1 p q r 1 1 1) :
    ∃ ℓ, p = genCohnP1 1 ℓ ∧ q = genCohnQ1 1 ℓ ∧ r = genCohnR1 1 ℓ :=
  (isGenCohnTriple_one_iff 1).2 _ _ _ h

end MathlibExtTest.NumberTheory.GeneralizedMarkovUniquenessCohnTripleOne
