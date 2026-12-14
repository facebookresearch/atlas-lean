/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biochemistry.SingleClassBindingIsotherm
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.Biochemistry.SingleClassBindingIsotherm`

With `R_T = 10` and `K_d = 2`, the equilibrium `[R] = 5`, `[L] = 2`, `[RL] = 5` is half occupied,
and the occupancy is half exactly at `[L] = K_d`.
-/

namespace DomainsTest.Biology.Biochemistry.SingleClassBindingIsotherm

open Domains.Biology.Biochemistry.SingleClassBindingIsotherm

-- The equilibrium `[R] = [RL] = 5` at `[L] = K_d = 2` has occupancy `θ(2) = 1 / 2`.
example : (5 : ℝ) / 10 = 2 / (2 + 2) :=
  ((singleClassBinding_occupancy (RT := 10) (Kd := 2) (by norm_num) (by norm_num)).1 5 2 5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

-- Half occupancy happens only at the dissociation constant.
example (l : ℝ) (hl : 0 ≤ l) (h : l / (2 + l) = 1 / 2) : l = 2 :=
  ((singleClassBinding_occupancy (RT := 1) (Kd := 2) (by norm_num) (by norm_num)).2.2.2.2.1
    l hl).1 h

#print axioms singleClassBinding_occupancy

end DomainsTest.Biology.Biochemistry.SingleClassBindingIsotherm
