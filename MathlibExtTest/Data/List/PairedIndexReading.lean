/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Data.List.PairedIndexReading

/-! A pair of strictly increasing index lists is more precise than a membership check. -/

namespace PairedReading.Tests

open List in
example : ([2,2] : List ℕ) <+ [2,7,2] ∧ ([2,2] : List ℕ) <+ [2,2] := by
  apply (List.common_sublist_iff_paired_read ..).mpr
  refine ⟨([(0,0),(2,1)] : List (Fin 3 × Fin 2)),?_,?_,rfl,rfl⟩ <;> decide

end PairedReading.Tests
