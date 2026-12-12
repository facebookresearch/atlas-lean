/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.NewformFrickeEigenvalue

/-! Tests for `MathlibExt.NumberTheory.ModularForms.NewformFrickeEigenvalue`. -/

open CongruenceSubgroup

namespace MathlibExtTest.NewformFrickeEigenvalue

-- A weight-two newform is a Fricke eigenform with eigenvalue `1` or `-1`.
example {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2} (hf : CuspForm.IsGamma0Newform f) :
    CuspForm.fricke N 2 f = f ∨ CuspForm.fricke N 2 f = -f := by
  obtain ⟨-, ε, hε | hε, h, -⟩ := hf.fricke_eigenvalue
  · left
    rw [h, hε, one_smul]
  · right
    rw [h, hε, neg_smul, one_smul]

-- The Fricke image of a newform is again in the new subspace.
example {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2} (hf : CuspForm.IsGamma0Newform f) :
    CuspForm.fricke N 2 f ∈ CuspForm.newSubmoduleGamma0 N 2 :=
  hf.fricke_eigenvalue.1 f hf.1

end MathlibExtTest.NewformFrickeEigenvalue
