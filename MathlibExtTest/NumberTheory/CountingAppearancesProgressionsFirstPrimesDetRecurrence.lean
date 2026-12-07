/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CountingAppearancesProgressionsFirstPrimesDetRecurrence
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory.CountingAppearancesProgressionsWanted

-- Evaluate the two-prime determinant directly, independently of the recurrence.
example : onesDiagDet (fun i : Fin 2 => if i = 0 then 2 else 3) = 5 := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j =>
    if i = j then ((if i = 0 then 2 else 3 : ℕ) : ℤ) else 1
  change A.det = 5
  exact (Matrix.det_fin_two A).trans (by norm_num [A, Matrix.of_apply])

-- The first index at which the recurrence applies is two.
example : onesDiagDet (firstPrimes 2) =
    borderedOnesDiagDet (firstPrimes 1) +
      ((Nat.nth Nat.Prime 1 : ℤ) - 1) * onesDiagDet (firstPrimes 1) :=
  onesDiagDet_firstPrimes_recurrence 2 (by decide)
