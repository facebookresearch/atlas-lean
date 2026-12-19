/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biochemistry.PseudoFirstOrderBinding
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.Biochemistry.PseudoFirstOrderBinding`

Without ligand (`c = 0`) the observed rate equals `k_off`.
-/

namespace DomainsTest.Biology.Biochemistry.PseudoFirstOrderBinding

open Domains.Biology.Biochemistry.PseudoFirstOrderBinding
open MathlibExt.Biology.Biophysics.CompartmentKinetics

example (y : ℝ → ℝ) (hy0 : y 0 = 0) (hy : IsSolution (2 * 0 + 3) (2 * 0 * 5) y) :
    (2 : ℝ) * 0 + 3 = 3 :=
  ((pseudoFirstOrder_binding (kon := 2) (koff := 3) (RT := 5) (c := 0) (y₀ := 0) (by norm_num)
    (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num) y hy0 hy).2.2.2.2).mpr rfl

#print axioms pseudoFirstOrder_binding

end DomainsTest.Biology.Biochemistry.PseudoFirstOrderBinding
