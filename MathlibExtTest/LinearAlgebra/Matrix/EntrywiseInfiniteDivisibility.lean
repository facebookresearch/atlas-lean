/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.EntrywiseInfiniteDivisibility
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.EntrywiseInfiniteDivisibility

private abbrev M := Matrix (Fin 3) (Fin 3) ℝ

-- This has two support classes. Its first block has a constant negative logarithm: the log is
-- not positive semidefinite on the whole block, but its quadratic form is zero on zero-sum vectors.
example : let A : M := !![1 / 2, 1 / 2, 0; 1 / 2, 1 / 2, 0; 0, 0, 2]
    ∀ t : ℝ, 0 < t → (A.map (· ^ t)).PosSemidef := by
  intro A
  have hs : A.IsSymm := by apply IsSymm.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl
  have hn (i j) : 0 ≤ A i j := by fin_cases i <;> fin_cases j <;> norm_num [A]
  have hd (i) : 0 < A i i := by fin_cases i <;> norm_num [A]
  apply (posSemidef_all_entrywise_rpow_iff A hs hn hd).mpr
  have flat (a i j) (hi : 0 < A a i) (hj : 0 < A a j) : A i j = A a a := by
    fin_cases a <;> fin_cases i <;> fin_cases j <;> norm_num [A] at *
  constructor
  · refine ⟨hd, fun {i j} h ↦ ?_, fun {i j k} h1 h2 ↦ ?_⟩
    · rwa [hs.apply i j]
    · rw [flat j i k (by rwa [hs.apply i j]) h2]; exact hd j
  · intro a x hx
    let C := {i : Fin 3 // 0 < A a i}
    have equal : ((A.submatrix (fun i : C ↦ i.val) Subtype.val).map Real.log) =
        of (fun (_ _ : C) ↦ Real.log (A a a)) := by
      ext i j
      change Real.log (A i.val j.val) = Real.log (A a a)
      exact congrArg Real.log (flat a i j i.property j.property)
    rw [equal]; simp [dotProduct, mulVec, ← Finset.mul_sum, hx]

-- A chain of two positive off-diagonal entries is impossible when its endpoints have a zero.
example : let A : M := !![1, 1 / 2, 0; 1 / 2, 1, 1 / 2; 0, 1 / 2, 1]
    ¬ ∀ t : ℝ, 0 < t → (A.map (· ^ t)).PosSemidef := by
  intro A h
  have hs : A.IsSymm := by apply IsSymm.ext; intro i j; fin_cases i <;> fin_cases j <;> rfl
  have hn (i j) : 0 ≤ A i j := by fin_cases i <;> fin_cases j <;> norm_num [A]
  have hd (i) : 0 < A i i := by fin_cases i <;> norm_num [A]
  have e := ((posSemidef_all_entrywise_rpow_iff A hs hn hd).mp h).1
  have bad := e.trans (x := 0) (y := 1) (z := 2) (by norm_num [A]) (by norm_num [A])
  norm_num [A] at bad

-- A positive-entry Gram matrix can still fail the logarithm test: the vector (1,-2,1)
-- gives log(80/81). Thus the class condition is independent of the support obstruction.
example : let A : M := !![1, 1, 1; 1, 2, 3; 1, 3, 5]
    A.PosSemidef ∧ ¬ ∀ t : ℝ, 0 < t → (A.map (· ^ t)).PosSemidef := by
  intro A
  let v : Fin 3 → ℝ := ![0, 1, 2]
  have rep : A = vecMulVec 1 (star (1 : Fin 3 → ℝ)) + vecMulVec v (star v) := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, v, vecMulVec_apply]
  have p : A.PosSemidef := rep ▸ (posSemidef_vecMulVec_self_star (1 : Fin 3 → ℝ)).add
    (posSemidef_vecMulVec_self_star v)
  refine ⟨p, fun h ↦ ?_⟩
  have pos (i j) : 0 < A i j := by fin_cases i <;> fin_cases j <;> norm_num [A]
  have cp := ((posSemidef_all_entrywise_rpow_iff A p.isHermitian.isSymm
    (fun i j ↦ (pos i j).le) (fun i ↦ pos i i)).mp h).2 0
  let C := {i : Fin 3 // 0 < A 0 i}
  let e : Fin 3 ≃ C := ⟨fun i ↦ ⟨i, pos _ _⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let x : C → ℝ := fun i ↦ ![1, -2, 1] i.val
  have sum (f : C → ℝ) : ∑ i, f i = ∑ i, f (e i) := (e.sum_comp f).symm
  have hx : ∑ i, x i = 0 := by rw [sum]; norm_num [x, e, Fin.sum_univ_succ]
  have bad := cp x hx
  have q : (∑ i : C, x i * ∑ j : C, Real.log (A i.val j.val) * x j) =
      ∑ i : Fin 3, x (e i) * ∑ j : Fin 3, Real.log (A i j) * x (e j) := by
    rw [sum]; apply Finset.sum_congr rfl; intro i _
    exact congrArg (x (e i) * ·) (sum (fun j : C ↦ Real.log (A i j.val) * x j))
  change 0 ≤ ∑ i : C, x i * ∑ j : C, Real.log (A i.val j.val) * x j at bad
  rw [q] at bad; norm_num [x, e, A, Fin.sum_univ_succ] at bad
  have hlog := Real.log_lt_log (by norm_num : (0 : ℝ) < 2 ^ 4 * 5)
    (by norm_num : (2 : ℝ) ^ 4 * 5 < 3 ^ 4)
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  linarith only [bad, hlog]

end MathlibExtTest.LinearAlgebra.Matrix.EntrywiseInfiniteDivisibility
