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

-- Each of the four conclusions discharges a hypothesis in one line.
example (ε : ℂ) (hf : CuspForm.fricke N 2 f = -ε • f) :
    Differentiable ℂ (CuspForm.completedLFunction N f) :=
  (CuspForm.completedLFunction_properties_of_fricke_eq_neg_smul N f ε hf).1

example (ε : ℂ) (hf : CuspForm.fricke N 2 f = -ε • f) :
    RapidDecayInStrips (CuspForm.completedLFunction N f) Set.univ :=
  (CuspForm.completedLFunction_properties_of_fricke_eq_neg_smul N f ε hf).2.1

example (ε : ℂ) (hf : CuspForm.fricke N 2 f = -ε • f) (s : ℂ) :
    CuspForm.completedLFunction N f (2 - s) = ε * CuspForm.completedLFunction N f s :=
  (CuspForm.completedLFunction_properties_of_fricke_eq_neg_smul N f ε hf).2.2.1 s

example (ε : ℂ) (hf : CuspForm.fricke N 2 f = -ε • f) {s : ℂ} (hs : 2 < s.re) :
    CuspForm.completedLFunction N f s = (N : ℂ) ^ (s / 2) * (2 * π) ^ (-s) * Gamma s *
      LSeries (fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n) s :=
  (CuspForm.completedLFunction_properties_of_fricke_eq_neg_smul N f ε hf).2.2.2 s hs

-- The two conventions agree.
example (ε : ℂ) (hf : CuspForm.fricke N 2 f = ε • f) (s : ℂ) :
    CuspForm.completedLFunction N f (2 - s) = -ε * CuspForm.completedLFunction N f s :=
  (CuspForm.completedLFunction_properties_of_fricke_eq_neg_smul N f (-ε)
    (by rw [neg_neg, hf])).2.2.1 s

example (ε : ℂ) (hf : CuspForm.fricke N 2 f = ε • f) (s : ℂ) :
    CuspForm.completedLFunction N f s = -ε * CuspForm.completedLFunction N f (2 - s) :=
  CuspForm.completedLFunction_eq_neg_smul_two_sub_of_fricke_eq_smul N f ε hf s

end MathlibExtTest.HeckeFunctionalEquation
