/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.ModularPolynomial.ConjugateExpansions

open ModularCurve ModularCurve.PhiGen UpperHalfPlane

/-- At `ℓ = 2`, the series `j(t⁴)` is the expansion of `j(2τ)` in `t = e^{πiτ}`. -/
example : RealL 2 (conj 2 (expRootUnit 2) 0)
    (fun τ => WLight.jFunction (ModularForm.heckeDiagMatrix 2 • τ)) :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  (realL_conj_jFunction 2).1

/-- For a prime `ℓ`, the twisted series are the expansions of `j((τ + b)/ℓ)`. -/
example (ℓ : ℕ) [Fact ℓ.Prime] (b : Fin ℓ) (τ : ℍ) :
    HasSum (fun m : ℤ => (conj ℓ (expRootUnit ℓ) b.succ).coeff m *
        Function.Periodic.qParam ℓ (τ : ℂ) ^ m)
      (WLight.jFunction (ModularForm.heckeUpperMatrix ℓ (b : ℕ) • τ)) :=
  (realL_conj_jFunction ℓ).2 b τ
