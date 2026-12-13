/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.HeckeFunctionalEquation

/-! Tests for `MathlibExt.NumberTheory.ModularForms.HeckeFunctionalEquation`. -/

open Complex CongruenceSubgroup MetaMathlibExt.OesterleFundamentalIdentity
open scoped Real

namespace MathlibExtTest.HeckeFunctionalEquation

variable (N : ℕ) [NeZero N] (f : CuspForm (Gamma0 N) 2)

-- The functional equation for `f ∣[2] W_N = ε f`.
example (ε : ℂ) (hf : CuspForm.fricke N 2 f = ε • f) (s : ℂ) :
    CuspForm.completedLFunction N f s = -ε * CuspForm.completedLFunction N f (2 - s) :=
  CuspForm.completedLFunction_eq_neg_smul_two_sub_of_fricke_eq_smul N f ε hf s

end MathlibExtTest.HeckeFunctionalEquation
