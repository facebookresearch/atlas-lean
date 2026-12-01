/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.NumberTheory.ModularForms.Cusps
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# Cusp forms for `Γ(N)` invariant under a larger group

A cusp form for `Γ(N)` that is invariant under the slash action of a subgroup `Γ'` of `SL(2, ℤ)`
(in use, `Γ' ≥ Γ(N)`) is a cusp form for `Γ'` (`CuspForm.ofSlashInvariant`): it is holomorphic,
and every cusp of `Γ'` is a cusp of `SL(2, ℤ)`, hence of `Γ(N)`, where it vanishes. This is used in
the proof of the Atkin–Lehner main lemma (D. Carlton, *On a Result of Atkin and Lehner*,
arXiv:math/9903131, §2), where the invariant vectors of subgroups of `SL(2, ZMod N)` in
`S_k(Γ(N))` are cusp forms for the corresponding congruence subgroups.
-/

@[expose] public section

set_option autoImplicit false

open Matrix CongruenceSubgroup ModularForm UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace CuspForm

variable {N : ℕ} [NeZero N] {k : ℤ} {Γ' : Subgroup SL(2, ℤ)}

-- The image of `γ ∈ SL(2, ℤ)` in `GL(2, ℝ)` through `mapGL` is the one the slash action uses.
private theorem mapGL_eq_toGL_map (γ : SL(2, ℤ)) : SpecialLinearGroup.mapGL ℝ γ =
    SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) γ) := by
  rw [SpecialLinearGroup.mapGL.eq_1, algebraMap_int_eq, MonoidHom.comp_apply]

-- A cusp form for `Γ(N)` invariant under a subgroup `Γ'` of `SL(2, ℤ)` is a cusp form for `Γ'`.
-- (In use `Γ(N) ≤ Γ'`; the construction does not need it.)
noncomputable def ofSlashInvariant (f : CuspForm (Gamma N) k)
    (hf : ∀ γ ∈ Γ', ⇑f ∣[k] γ = ⇑f) : CuspForm (Γ' : Subgroup (GL (Fin 2) ℝ)) k where
  toFun := f
  slash_action_eq' γ hγ := by
    obtain ⟨γ', hγ', rfl⟩ := Subgroup.mem_map.mp hγ
    rw [mapGL_eq_toGL_map, ← SL_slash]
    exact hf γ' hγ'
  holo' := f.holo'
  zero_at_cusps' {c} hc := by
    have hSL : IsCusp c (SpecialLinearGroup.mapGL ℝ).range :=
      hc.mono (Subgroup.map_le_range _ _)
    exact f.zero_at_cusps' ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z
      (Gamma N : Subgroup (GL (Fin 2) ℝ))).mpr hSL)

-- The underlying function of `ofSlashInvariant f hf` is that of `f`.
theorem coe_ofSlashInvariant (f : CuspForm (Gamma N) k)
    (hf : ∀ γ ∈ Γ', ⇑f ∣[k] γ = ⇑f) : ⇑(ofSlashInvariant f hf) = ⇑f :=
  rfl

end CuspForm
