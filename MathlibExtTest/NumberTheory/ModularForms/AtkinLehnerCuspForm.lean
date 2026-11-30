/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.AtkinLehnerCuspForm

/-! Tests for `MathlibExt.NumberTheory.ModularForms.AtkinLehnerCuspForm`. -/

open CongruenceSubgroup ModularForm
open scoped MatrixGroups

namespace MathlibExtTest.AtkinLehnerCuspForm

variable {N Q : ℕ} [NeZero N] (W : AtkinLehnerDatum N Q)

-- The Atkin–Lehner operator is the slash by the datum's matrix.
example (k : ℤ) (f : CuspForm (Gamma0 N) k) :
    ⇑(CuspForm.atkinLehner W k f) = alSlash W k ⇑f :=
  CuspForm.coe_atkinLehner W k f

-- In weight two it is an involution.
example (f : CuspForm (Gamma0 N) 2) :
    CuspForm.atkinLehner W 2 (CuspForm.atkinLehner W 2 f) = f := by
  rw [CuspForm.atkinLehner_atkinLehner]
  simp

-- It is self-adjoint for the Petersson product in weight two.
example (f g : CuspForm (Gamma0 N) 2) :
    CuspForm.petersson (CuspForm.atkinLehner W 2 f) g =
      CuspForm.petersson f (CuspForm.atkinLehner W 2 g) := by
  have h2 : CuspForm.atkinLehner W 2 (CuspForm.atkinLehner W 2 g) = g := by
    rw [CuspForm.atkinLehner_atkinLehner]
    simp
  calc CuspForm.petersson (CuspForm.atkinLehner W 2 f) g
      = CuspForm.petersson (CuspForm.atkinLehner W 2 f)
          (CuspForm.atkinLehner W 2 (CuspForm.atkinLehner W 2 g)) := by rw [h2]
    _ = CuspForm.petersson f (CuspForm.atkinLehner W 2 g) :=
        CuspForm.petersson_atkinLehner_atkinLehner W f _

-- It normalizes `Γ₀(N)`.
example {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) : ∃ γ' ∈ Gamma0 N,
    W.alGL * Matrix.SpecialLinearGroup.mapGL ℝ γ = Matrix.SpecialLinearGroup.mapGL ℝ γ' * W.alGL :=
  W.exists_alGL_mul_mapGL_eq hγ

end MathlibExtTest.AtkinLehnerCuspForm
