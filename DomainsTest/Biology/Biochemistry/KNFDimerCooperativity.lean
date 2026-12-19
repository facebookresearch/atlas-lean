/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biochemistry.KNFDimerCooperativity
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.Biochemistry.KNFDimerCooperativity`

With `K_s = K_t = 1`, `K_AB = 1` and `K_BB = 4 > K_AB²`, the dimer is positively cooperative at
every ligand concentration, and its Hill coefficient at half saturation is `2 / (1 + 1/2) = 4/3`.
-/

namespace DomainsTest.Biology.Biochemistry.KNFDimerCooperativity

open Domains.Biology.Biochemistry.KNFDimerCooperativity

example : (2 : ℝ) / (1 + 1 / √4) = 4 / 3 := by
  have : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [this]
  norm_num

-- Positive cooperativity at `x = 1`, since `K_BB = 4 > 1 = K_AB²`.
example := ((knfDimer_cooperativity (Ks := 1) (Kt := 1) (KAB := 1) (KBB := 4) one_pos one_pos
  one_pos (by norm_num)).2.1 1 one_pos).1.mpr (by norm_num)

#print axioms knfDimer_cooperativity

end DomainsTest.Biology.Biochemistry.KNFDimerCooperativity
