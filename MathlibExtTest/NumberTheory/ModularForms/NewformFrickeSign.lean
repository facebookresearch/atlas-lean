/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.NewformFrickeSign

/-! Tests for `MathlibExt.NumberTheory.ModularForms.NewformFrickeSign`. -/

open CongruenceSubgroup

namespace MathlibExtTest.NewformFrickeSign

-- The Fricke sign of a weight-two newform.
example {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2} (hf : CuspForm.IsGamma0Newform f) :
    ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ CuspForm.fricke N 2 f = -ε • f :=
  hf.exists_fricke_eq_neg_smul

-- The Fricke involution maps a weight-two newform to `f` or `-f`.
example {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2} (hf : CuspForm.IsGamma0Newform f) :
    CuspForm.fricke N 2 f = f ∨ CuspForm.fricke N 2 f = -f := by
  obtain ⟨ε, hε | hε, h⟩ := hf.exists_fricke_eq_neg_smul
  · right
    rw [h, hε, neg_smul, one_smul]
  · left
    rw [h, hε, neg_neg, one_smul]

end MathlibExtTest.NewformFrickeSign
