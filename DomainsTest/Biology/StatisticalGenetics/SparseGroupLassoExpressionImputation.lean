/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.SparseGroupLassoExpressionImputation

/-!
# Tests for the sparse group-lasso criterion

For one SNP and one tissue with one sample, design $X = 1$ and response $Y = 2$, the criterion
with $\lambda_1 = \lambda_2 = 1$ has exactly one minimizer, because the design is injective.
With two SNPs, the zero design and no penalties, every effect matrix fits equally well, and the
criterion still attains its minimum.
-/

open Matrix

namespace DomainsTest.Biology.StatisticalGenetics.SparseGroupLassoExpressionImputation

open WantedExt.Biology.SparseGroupLassoExpressionImputationWanted

example : ∃! Bhat : Matrix (Fin 1) (Fin 1) ℝ,
    IsMinOn (sparseGroupLassoObjective (fun _ => 1) (fun _ => 1) (fun _ _ => 2) 1 1)
      Set.univ Bhat := by
  have h := sparseGroupLassoExpressionImputation (M := 1) (P := 1) (fun _ => 1)
    (fun _ => one_pos) (fun _ => 1) (fun _ _ => 2) 1 1 zero_le_one zero_le_one
  exact h.2.2.1 (h.2.2.2 fun _ u v huv => by simpa using huv)

example : ∃ Bhat : Matrix (Fin 2) (Fin 1) ℝ,
    IsMinOn (sparseGroupLassoObjective (fun _ => 1) (fun _ => 0) (fun _ _ => 2) 0 0)
      Set.univ Bhat :=
  (sparseGroupLassoExpressionImputation (M := 2) (P := 1) (fun _ => 1) (fun _ => one_pos)
    (fun _ => 0) (fun _ _ => 2) 0 0 le_rfl le_rfl).2.1

end DomainsTest.Biology.StatisticalGenetics.SparseGroupLassoExpressionImputation
