/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.SpecimenPooling

/-!
# Tests for pooling raw counts by specimen

Three cells are assigned to three specimens: the first two cells to specimen `0`, the third to
specimen `1`, and no cell to specimen `2`. Their two differently labelled features have nonconstant
raw counts. The examples check the pooled feature columns separately, the row totals, and the empty
specimen fiber.
-/

set_option autoImplicit false

namespace DomainsTest.Biology.Omics.SpecimenPooling

open WantedExt.Biology.SpecimenPoolingWanted

private def cellCounts (ij : Fin 3 × Fin 2) : ℕ :=
  2 ^ ij.1.val + 3 * ij.2.val

private def specimenOf (i : Fin 3) : Fin 3 :=
  if i.val < 2 then 0 else 1

private def pooled : (Fin 3 → Fin 2 → ℕ) × (Fin 3 → ℕ) :=
  (specimenPooling (Fin 3) (Fin 2) (Fin 3) cellCounts specimenOf).1

example : pooled.1 0 0 = 3 ∧ pooled.1 0 1 = 9 ∧
    pooled.1 1 0 = 4 ∧ pooled.1 1 1 = 7 := by
  decide

example : pooled.2 0 = 12 ∧ pooled.2 1 = 11 := by
  decide

example : pooled.1 2 0 = 0 ∧ pooled.1 2 1 = 0 ∧ pooled.2 2 = 0 := by
  decide

end DomainsTest.Biology.Omics.SpecimenPooling
