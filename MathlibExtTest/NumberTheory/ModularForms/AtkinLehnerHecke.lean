/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.AtkinLehnerHecke

/-! Tests for `MathlibExt.NumberTheory.ModularForms.AtkinLehnerHecke`. -/

open CongruenceSubgroup ModularForm

namespace MathlibExtTest.AtkinLehnerHecke

variable {N Q : ℕ} [NeZero N] (W : AtkinLehnerDatum N Q)

-- The Atkin–Lehner operator commutes with `T_ℓ` for primes `ℓ ∤ N`.
example (k : ℤ) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) (f : CuspForm (Gamma0 N) k) :
    CuspForm.atkinLehner W k (CuspForm.heckeTLin k hℓ hℓN f) =
      CuspForm.heckeTLin k hℓ hℓN (CuspForm.atkinLehner W k f) :=
  CuspForm.atkinLehner_heckeTLin W k hℓ hℓN f

-- A `T_ℓ`-eigenform is sent to a `T_ℓ`-eigenform with the same eigenvalue.
example (k : ℤ) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N) (f : CuspForm (Gamma0 N) k) (c : ℂ)
    (hf : CuspForm.heckeTLin k hℓ hℓN f = c • f) :
    CuspForm.heckeTLin k hℓ hℓN (CuspForm.atkinLehner W k f) = c • CuspForm.atkinLehner W k f := by
  rw [← CuspForm.atkinLehner_heckeTLin, hf, map_smul]

end MathlibExtTest.AtkinLehnerHecke
