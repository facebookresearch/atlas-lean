/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.AtkinLehnerTransport

@[expose] public section

open ModularForm

/-- `f ∣ diag(N, 1)⁻¹`, transported to `Γ(N)` and back to level `N`, is `f`. -/
example {N : ℕ} [NeZero N] {k : ℤ} (f : CuspForm (CongruenceSubgroup.Gamma0 N) k) :
    ⇑(CuspForm.ofGammaNUpper (NeZero.ne N) (CuspForm.toGammaN f) fun _ hγ =>
      CuspForm.coe_toGammaN f ▸ CuspForm.slash_heckeDiagMatrix_inv_slash_of_dvd f hγ) = ⇑f := by
  rw [CuspForm.coe_ofGammaNUpper, CuspForm.coe_toGammaN, ← SlashAction.slash_mul,
    inv_mul_cancel, SlashAction.slash_one]
