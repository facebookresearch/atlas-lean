/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LeonardoPCompanionQPowApply

namespace MathlibExtTest.NumberTheory.LeonardoPSeqBZRecurrence

open MathlibExt.NumberTheory.LeonardoPWanted (seqBZ seqBZ_of_mem_one_mid
  seqBZ_of_mem_special seqBZ_of_mem_zero)
open MathlibExt.NumberTheory.LeonardoPCompanionQPowApply (seqBZ_recurrence)

-- Compute both sides from the initial values at the two residue classes modulo 2.
example : seqBZ 2 1 = seqBZ 2 (1 - 1) + seqBZ 2 (1 - 2 - 1) +
    (if (1 : ℕ) % 2 = 1 % 2 then 1 else if (1 : ℕ) % 2 = 2 % 2 then -1 else 0) := by
  rw [show (1 - 1 : ℤ) = 0 by decide, show (1 - 2 - 1 : ℤ) = -2 by decide,
    seqBZ_of_mem_one_mid 2 1 (by decide) (by decide),
    seqBZ_of_mem_zero 2 0 (by decide) (by decide) (by decide),
    seqBZ_of_mem_zero 2 (-2) (by decide) (by decide) (by decide)]
  decide

example : seqBZ 2 2 = seqBZ 2 (2 - 1) + seqBZ 2 (2 - 2 - 1) +
    (if (2 : ℕ) % 2 = 1 % 2 then 1 else if (2 : ℕ) % 2 = 2 % 2 then -1 else 0) := by
  have hspecial : seqBZ 2 (-1) = 1 := seqBZ_of_mem_special 2 (by decide)
  rw [show (2 - 1 : ℤ) = 1 by decide, show (2 - 2 - 1 : ℤ) = -1 by decide,
    seqBZ_of_mem_one_mid 2 2 (by decide) (by decide),
    seqBZ_of_mem_one_mid 2 1 (by decide) (by decide), hspecial]
  decide

-- The ordinary residue class is present for p = 3.
example : seqBZ 3 3 = seqBZ 3 (3 - 1) + seqBZ 3 (3 - 3 - 1) +
    (if (3 : ℕ) % 3 = 1 % 3 then 1 else if (3 : ℕ) % 3 = 2 % 3 then -1 else 0) := by
  rw [show (3 - 1 : ℤ) = 2 by decide, show (3 - 3 - 1 : ℤ) = -1 by decide,
    seqBZ_of_mem_one_mid 3 3 (by decide) (by decide),
    seqBZ_of_mem_one_mid 3 2 (by decide) (by decide),
    seqBZ_of_mem_zero 3 (-1) (by decide) (by decide) (by decide)]
  decide

-- A client uses the inhomogeneous recurrence past the initial window.
example : seqBZ 2 3 = seqBZ 2 2 + seqBZ 2 0 + 1 :=
  seqBZ_recurrence 2 3 (by decide) (by decide)

end MathlibExtTest.NumberTheory.LeonardoPSeqBZRecurrence
