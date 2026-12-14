/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.ConjugateToLift

open MetaMathlibExt.ConjugateToLift

-- A homomorphism to `GL n 𝒪` is conjugate to a lift of its own reduction.
example {𝒪 : Type} [CommRing 𝒪] [IsLocalRing 𝒪] {H : Type} [Group H] [Finite H]
    (hH : IsUnit (Nat.card H : IsLocalRing.ResidueField 𝒪)) (n : Type) [Fintype n]
    [DecidableEq n] (σ : H →* Matrix.GeneralLinearGroup n 𝒪) :
    ∃ P : Matrix.GeneralLinearGroup n 𝒪, ∀ x : H,
      Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) (P * σ x * P⁻¹) =
        Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) (σ x) :=
  exists_conj_map_eq hH σ ((Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪)).comp σ)
    fun _ => rfl

-- Two conjugate homomorphisms to `GL n k`, with `k` the residue field: a lift of the first is
-- conjugate to a lift of the second.
example {𝒪 : Type} [CommRing 𝒪] [IsLocalRing 𝒪] {H : Type} [Group H] [Finite H]
    (hH : IsUnit (Nat.card H : IsLocalRing.ResidueField 𝒪)) (n : Type) [Fintype n]
    [DecidableEq n] (σ : H →* Matrix.GeneralLinearGroup n 𝒪)
    (g : Matrix.GeneralLinearGroup n (IsLocalRing.ResidueField 𝒪)) :
    ∃ P : Matrix.GeneralLinearGroup n 𝒪, ∀ x : H,
      Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) (P * σ x * P⁻¹) =
        g * Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) (σ x) * g⁻¹ :=
  exists_conj_map_eq hH σ
    ((MulAut.conj g).toMonoidHom.comp
      ((Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪)).comp σ))
    fun x => by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        Units.val_mul]
      rw [Matrix.coe_units_inv]
      exact (Matrix.charpoly_units_conj g _).symm
