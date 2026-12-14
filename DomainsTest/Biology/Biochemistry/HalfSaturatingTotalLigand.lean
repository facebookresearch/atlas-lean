/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biochemistry.HalfSaturatingTotalLigand
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.Biochemistry.HalfSaturatingTotalLigand`

With `R_T = 2` and `K_d = 1`, `EC₅₀ = 2`; the equilibrium `([R], [L], [RL]) = (1, 1, 1)` at
total ligand `2` is half occupied, with depletion `1 / 2 = 2 / (2 · 1 + 2)`.
-/

namespace DomainsTest.Biology.Biochemistry.HalfSaturatingTotalLigand

open Domains.Biology.Biochemistry.HalfSaturatingTotalLigand

example : (1 : ℝ) / (1 + 2 / 2) = 2 / (2 * 1 + 2) :=
  ((halfSaturating_totalLigand (RT := 2) (Kd := 1) (by norm_num) (by norm_num)).2.2.2.1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

#print axioms halfSaturating_totalLigand

end DomainsTest.Biology.Biochemistry.HalfSaturatingTotalLigand
