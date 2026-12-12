/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.DiscreteValuationRing.PrincipalUnitsQuotient
public import Mathlib.NumberTheory.Padics.PadicIntegers

@[expose] public section

open IsLocalRing IsDiscreteValuationRing

universe u

-- Level one: the class of a unit goes to its reduction, over any universe.
example {R : Type u} [CommRing R] [IsLocalRing R] (u : Rˣ) :
    unitsQuotientPrincipalUnitsOneEquiv R (u : Rˣ ⧸ principalUnits R 1) =
      Units.map (residue R : R →* ResidueField R) u :=
  unitsQuotientPrincipalUnitsOneEquiv_mk R u

-- Higher levels: the class of `u` goes to the class of `u - 1`.
example {B : Type u} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] {n : ℕ}
    (hn : 1 ≤ n) (u : principalUnits B n) :
    principalUnitsQuotientEquiv hn
        (u : principalUnits B n ⧸ (principalUnits B (n + 1)).subgroupOf (principalUnits B n)) =
      Multiplicative.ofAdd (Submodule.Quotient.mk ⟨((u : Bˣ) : B) - 1, u.2⟩) :=
  principalUnitsQuotientEquiv_mk hn u

-- The equivalence detects the next level: a level-`n` unit lies in `U ^ (n + 1)` exactly
-- when its image is trivial.
example {B : Type*} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] {n : ℕ}
    (hn : 1 ≤ n) (u : principalUnits B n) :
    principalUnitsQuotientEquiv hn
        (u : principalUnits B n ⧸ (principalUnits B (n + 1)).subgroupOf (principalUnits B n)) =
        1 ↔
      (u : Bˣ) ∈ principalUnits B (n + 1) := by
  rw [MulEquiv.map_eq_one_iff, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]

-- A concrete instance: the `p`-adic integers, at level one and at every higher level.
example (p : ℕ) [Fact p.Prime] :
    ∃ e : ℤ_[p]ˣ ⧸ principalUnits ℤ_[p] 1 ≃* (ResidueField ℤ_[p])ˣ,
      ∀ u : ℤ_[p]ˣ, e u = Units.map (residue ℤ_[p] : ℤ_[p] →* ResidueField ℤ_[p]) u :=
  unitFiltration_quotients.1

example (p : ℕ) [Fact p.Prime] (i : ℕ) (hi : 1 ≤ i) :
    ∃ e : ResidueField ℤ_[p] ≃ₗ[ResidueField ℤ_[p]] MaximalIdealGradedPiece ℤ_[p] i,
      ∀ (r : ℤ_[p]) (h : r * (p : ℤ_[p]) ^ i ∈ IsLocalRing.maximalIdeal ℤ_[p] ^ i),
        e (residue ℤ_[p] r) = Submodule.Quotient.mk ⟨r * (p : ℤ_[p]) ^ i, h⟩ :=
  (unitFiltration_quotients.2 i hi).2 _ PadicInt.irreducible_p
