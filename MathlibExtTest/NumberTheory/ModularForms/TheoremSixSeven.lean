/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.TheoremSixSeven

open MetaMathlibExt.DeligneSerre67

local notation "GQ" => (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)

-- Théorème 6.7 under its hypotheses.
example (hDel : Deligne61) (hCheb : MetaMathlibExt.FrobeniusFillsImage.ChebotarevFrob)
    {O : Subring ℂ} [IsDiscreteValuationRing O]
    [Finite (IsLocalRing.ResidueField O)] {ε : DirichletCharacter ℂ 5}
    {f : ModularForm (CongruenceSubgroup.Gamma1 5) ((1 : ℕ) : ℤ)}
    {a : ℕ → IsLocalRing.ResidueField O} (hℓO : ((3 : ℕ) : O) ∈ IsLocalRing.maximalIdeal O)
    (hD : IsDatum O 5 3 1 ε f a) :
    ∃ (F : Type) (_ : Field F) (ρ : GQ →* GL (Fin 2) F)
      (ι : F →+* IsLocalRing.ResidueField O), IsAttached O 5 3 1 ε a ρ ι :=
  exists_isAttached_of_isDatum hDel hCheb Nat.prime_three hℓO hD
