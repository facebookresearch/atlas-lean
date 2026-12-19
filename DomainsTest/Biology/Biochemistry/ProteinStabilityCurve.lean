/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biochemistry.ProteinStabilityCurve
import Mathlib.Tactic.NormNum

/-!
# Tests for `Domains.Biology.Biochemistry.ProteinStabilityCurve`

The enthalpy `ΔH°(T) = 300 + 2 (T - 300)` and entropy `ΔS°(T) = 1 + 2 ln (T / 300)` have
`ΔC_p = 2` and melting temperature `300`, so the theorem recovers them from their values at `300`.
-/

namespace DomainsTest.Biology.Biochemistry.ProteinStabilityCurve

open Domains.Biology.Biochemistry.ProteinStabilityCurve

example (T : ℝ) (hT : 0 < T) : (fun T : ℝ => 300 + 2 * (T - 300)) T =
    (fun T : ℝ => 300 + 2 * (T - 300)) 300 + 2 * (T - 300) := by
  have hH (T : ℝ) (_ : 0 < T) : HasDerivAt (fun T : ℝ => 300 + 2 * (T - 300)) 2 T := by
    simpa using (((hasDerivAt_id' T).sub_const 300).const_mul (2 : ℝ)).const_add 300
  have hS (T : ℝ) (hT : 0 < T) :
      HasDerivAt (fun T : ℝ => 1 + 2 * Real.log (T / 300)) (2 / T) T := by
    have := ((((hasDerivAt_id' T).div_const 300).log (by positivity)).const_mul (2 : ℝ)).const_add 1
    convert this using 1
    field_simp
  exact ((proteinStabilityCurve (R := 1) one_pos (by norm_num : (0 : ℝ) < 300) _ _ hH hS
    (by norm_num)).1 T hT).1

#print axioms proteinStabilityCurve

end DomainsTest.Biology.Biochemistry.ProteinStabilityCurve
