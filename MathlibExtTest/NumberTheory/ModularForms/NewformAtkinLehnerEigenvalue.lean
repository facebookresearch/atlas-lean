/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.NewformAtkinLehnerEigenvalue

/-! Tests for `MathlibExt.NumberTheory.ModularForms.NewformAtkinLehnerEigenvalue`. -/

open CongruenceSubgroup ModularForm

namespace MathlibExtTest.NewformAtkinLehnerEigenvalue

variable {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2}

-- The general statement.
example (hf : CuspForm.IsGamma0Newform f) {Q : ℕ} (W : AtkinLehnerDatum N Q) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ alSlash W 2 ⇑f = ε • ⇑f ∧
      (Q = N → CuspForm.fricke N 2 f = ε • f) :=
  hf.atkinLehner_eigenvalue W

-- For an exact divisor `Q`, a datum exists, so `f` has an Atkin–Lehner sign at `Q`.
example (hf : CuspForm.IsGamma0Newform f) {Q : ℕ} (hQ : Q ∣ N) (hcop : Q.Coprime (N / Q)) :
    ∃ (W : AtkinLehnerDatum N Q) (ε : ℂ), (ε = 1 ∨ ε = -1) ∧ alSlash W 2 ⇑f = ε • ⇑f := by
  obtain ⟨W⟩ := AtkinLehnerDatum.nonempty_of_dvd_of_coprime hQ hcop
  obtain ⟨ε, hε, h, -⟩ := hf.atkinLehner_eigenvalue W
  exact ⟨W, ε, hε, h⟩

-- The `Q = N` clause agrees with the Fricke eigenvalue.
example (hf : CuspForm.IsGamma0Newform f) (W : AtkinLehnerDatum N N) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ CuspForm.fricke N 2 f = ε • f := by
  obtain ⟨ε, hε, -, h⟩ := hf.atkinLehner_eigenvalue W
  exact ⟨ε, hε, h rfl⟩

end MathlibExtTest.NewformAtkinLehnerEigenvalue
