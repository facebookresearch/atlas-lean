/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.SlashInvariantGammaN

open Matrix CongruenceSubgroup ModularForm
open scoped MatrixGroups ModularForm

/-- A cusp form for `Γ(N)` invariant under `Γ₀(N)` is a cusp form for `Γ₀(N)`, with the same
underlying function. -/
example (N : ℕ) [NeZero N] (k : ℤ) (f : CuspForm (Gamma N) k)
    (hf : ∀ γ ∈ Gamma0 N, ⇑f ∣[k] γ = ⇑f) :
    ⇑(CuspForm.ofSlashInvariant f hf) = ⇑f :=
  CuspForm.coe_ofSlashInvariant f hf
