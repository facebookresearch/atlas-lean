/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PadovanPerrinSolutionRoots

open MetaMathlibExt Polynomial

-- A genuine fifth-order specialization at the first tail index.
example (v : ℕ → ℂ) (hv : (padovanPerrinRecurrence 1 2 2 3).IsSolution v) :
    v 5 = ∑ m ∈ Finset.range 5,
      (2 * v m + if m < 3 then v (m + 2) else 0) *
        ((X ^ 5 - X ^ 2 - C (2 : ℂ)).roots.map fun x =>
          x ^ (4 - m) / (derivative (X ^ 5 - X ^ 2 - C (2 : ℂ))).eval x).sum := by
  simpa using padovanPerrin_eq_sum_roots 1 2 2 3 (by decide) (by decide) (by decide)
    (by decide) v (by simpa using hv) 5 (by decide)

#print axioms padovanPerrin_eq_sum_roots
