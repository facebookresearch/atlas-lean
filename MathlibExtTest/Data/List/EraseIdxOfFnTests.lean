/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Data.List.EraseIdxOfFn

/-!
# Ordered deletion of finite integer tuples

These boundary cases delete the unique entry, either end of a two-entry
tuple, and each ordered pair of positions in a three-entry tuple. The
remaining integer distinguishes the deletion order.
-/

set_option autoImplicit false

namespace EraseIdxOfFnTests

private def one : Fin 1 → ℤ := fun _ => 7
private def two : Fin 2 → ℤ := ![3, 7]
private def three : Fin 3 → ℤ := ![2, 3, 5]

example : (List.ofFn one).eraseIdx 0 = [] := by
  rw [List.eraseIdx_ofFn one (0 : Fin 1)]
  rfl

example : (List.ofFn two).eraseIdx 0 = [7] := by
  rw [List.eraseIdx_ofFn two (0 : Fin 2)]
  rfl

example : (List.ofFn two).eraseIdx 1 = [3] := by
  rw [List.eraseIdx_ofFn two (1 : Fin 2)]
  rfl

example : ((List.ofFn two).eraseIdx 1).eraseIdx 0 = [] := by
  rw [List.eraseIdx_eraseIdx_ofFn two (0 : Fin 1) 0 le_rfl]
  rfl

example : ((List.ofFn three).eraseIdx 1).eraseIdx 0 = [5] := by
  rw [List.eraseIdx_eraseIdx_ofFn three (0 : Fin 2) 0 le_rfl]
  rfl

example : ((List.ofFn three).eraseIdx 2).eraseIdx 0 = [3] := by
  rw [List.eraseIdx_eraseIdx_ofFn three (0 : Fin 2) 1 (by decide)]
  rfl

example : ((List.ofFn three).eraseIdx 2).eraseIdx 1 = [2] := by
  rw [List.eraseIdx_eraseIdx_ofFn three (1 : Fin 2) 1 le_rfl]
  rfl

end EraseIdxOfFnTests
