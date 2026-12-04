/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ModularForms.SlashRepGammaN

open Matrix CongruenceSubgroup ModularForm
open scoped MatrixGroups ModularForm

/-- For positive `N`, the class of `γ` acts on `S_k(Γ(N))` as the slash by `γ⁻¹`. -/
example (N : ℕ) [NeZero N] (k : ℤ) (γ : SL(2, ℤ)) (f : CuspForm (Gamma N) k) :
    ⇑(CuspForm.gammaNRep N k (SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ) f) =
      ⇑f ∣[k] γ⁻¹ :=
  CuspForm.coe_gammaNRep_map γ f

/-- An element of `Γ(N)` acts trivially. -/
example (N : ℕ) (k : ℤ) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma N) (f : CuspForm (Gamma N) k) :
    CuspForm.slashSL γ f = f := by
  rw [CuspForm.slashSL_of_mem hγ, LinearMap.id_apply]
