/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.Fold

/-! Tests for left folds and list operations in polynomial time. -/

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

-- Two steps of the fold of addition over `[1, 2, 3]`.
example : (foldStep (fun (_ : Unit) (s x : ℕ) => s + x))^[2] ((), 0, [1, 2, 3]) =
    ((), 3, [3]) := by
  rw [foldStep_iterate]
  rfl

example : listHead [(3 : ℕ), 4] = 3 := listHead_cons _ _

example : IsPolyTime fun l : List ℕ => l.reverse := isPolyTime_reverse isPolyTime_fun_id

example : IsPolyTime fun q : List ℕ × List Bool => q.1.zip q.2 :=
  isPolyTime_zip isPolyTime_prod_fst isPolyTime_prod_snd

example : IsPolyTime fun q : List Bool × List Unit => q.1.drop q.2.length :=
  isPolyTime_drop isPolyTime_prod_fst isPolyTime_prod_snd

example : IsPolyTime fun q : List Bool × List Unit => q.1.getD q.2.length false :=
  isPolyTime_getD isPolyTime_prod_fst isPolyTime_prod_snd (isPolyTime_fun_const false)
