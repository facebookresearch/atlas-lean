/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biochemistry.ExactBindingLigandDepletion
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.Biochemistry.ExactBindingLigandDepletion`

With `R_T = 2`, `L_T = 3` and `K_d = 2`, the equilibrium is `[R] = 1`, `[L] = 2`, `[RL] = 1`,
and the closed form gives `1`; without ligand there is no complex.
-/

namespace DomainsTest.Biology.Biochemistry.ExactBindingLigandDepletion

open Domains.Biology.Biochemistry.ExactBindingLigandDepletion

-- The equilibrium `([R], [L], [RL]) = (1, 2, 1)` for `R_T = 2`, `L_T = 3`, `K_d = 2` has
-- complex concentration given by the closed form.
example : (1 : ℝ) = (2 + 3 + 2 - √((2 + 3 + 2) ^ 2 - 4 * 2 * 3)) / 2 :=
  ((exactBinding_ligandDepletion (RT := 2) (LT := 3) (Kd := 2) (by norm_num) (by norm_num)
    (by norm_num)).1.1.2 1 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num))

-- Without ligand there is no complex.
example : (2 + 0 + 5 - √((2 + 0 + 5) ^ 2 - 4 * 2 * 0)) / 2 = (0 : ℝ) :=
  ((exactBinding_ligandDepletion (RT := 2) (LT := 0) (Kd := 5) (by norm_num) le_rfl
    (by norm_num)).1.2.2.2.2.1).mpr rfl

#print axioms exactBinding_ligandDepletion

end DomainsTest.Biology.Biochemistry.ExactBindingLigandDepletion
