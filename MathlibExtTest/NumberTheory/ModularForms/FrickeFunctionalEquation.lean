/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.FrickeFunctionalEquation

/-! Tests for `MathlibExt.NumberTheory.ModularForms.FrickeFunctionalEquation`. -/

open Complex CongruenceSubgroup
open UpperHalfPlane hiding I
open scoped Real

namespace MathlibExtTest.FrickeFunctionalEquation

variable (N : ℕ) [NeZero N] (f : CuspForm (Gamma0 N) 2)

example : Differentiable ℂ (CuspForm.completedLFunction N f) :=
  CuspForm.differentiable_completedLFunction N f

example (s : ℂ) :
    CuspForm.completedLFunction N f (2 - s) =
      -CuspForm.completedLFunction N (CuspForm.fricke N 2 f) s :=
  CuspForm.completedLFunction_two_sub N f s

example {s : ℂ} (hs : 2 < s.re) :
    CuspForm.completedLFunction N f s = (N : ℂ) ^ (s / 2) * (2 * π) ^ (-s) * Gamma s *
      LSeries (fun n ↦ (qExpansion 1 f).coeff n) s :=
  CuspForm.completedLFunction_eq_LSeries N f hs

-- A Fricke eigenform satisfies `Λ(f, 2 - s) = ε Λ(f, s)`, and its eigenvalue is a sign.
example {ε : ℂ} (hf : CuspForm.fricke N 2 f = -ε • f) (s : ℂ) :
    CuspForm.completedLFunction N f (2 - s) = ε * CuspForm.completedLFunction N f s := by
  rw [CuspForm.completedLFunction_two_sub, hf, CuspForm.completedLFunction_smul]
  ring

example {ε : ℂ} (hf : CuspForm.fricke N 2 f = -ε • f) (h0 : f ≠ 0) : ε ^ 2 = 1 :=
  CuspForm.sq_eq_one_of_fricke_eq_neg_smul N f hf h0

-- At `N = 1` the scaling `√N` is trivial: `Λ(f, s) = ∫₀^∞ f(it) t^{s-1} dt`.
example (g : CuspForm (Gamma0 1) 2) (s : ℂ) :
    CuspForm.completedLFunction 1 g s = mellin (fun t : ℝ ↦ g (ofComplex (I * t))) s := by
  rw [CuspForm.completedLFunction_eq_mellin]
  simp

end MathlibExtTest.FrickeFunctionalEquation
