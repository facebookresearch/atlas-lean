/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.Elliptic.JInvariantDeterminesHomothety

/-!
# Tests for the $j$-invariant determining the homothety class
-/

set_option autoImplicit false

@[expose] public section

open scoped Pointwise UpperHalfPlane MatrixGroups

namespace PeriodPair

#check @lattice_eq_of_g₂_eq_of_g₃_eq
#check @discriminant_ne_zero
#check @exists_g₂_eq_g₃_eq_of_jInvariant_eq
#check @isHomothetic_of_jInvariant_eq
#check @exists_eq_smul_of_jInvariant_ofTau_eq
#check @jInvariant_eq_iff_isHomothetic
#check @jInvariant_ofTau_eq_iff

-- The denominator of `jInvariant` never vanishes, so `jInvariant` is never a junk value.
example (L : PeriodPair) : L.jInvariant * (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) = 1728 * L.g₂ ^ 3 := by
  rw [jInvariant, div_mul_cancel₀ _ L.discriminant_ne_zero]

-- Equal invariants give equal lattices, as sets of points.
example {L L' : PeriodPair} (h₂ : L.g₂ = L'.g₂) (h₃ : L.g₃ = L'.g₃) (x : ℂ) :
    x ∈ L.lattice ↔ x ∈ L'.lattice := by
  rw [lattice_eq_of_g₂_eq_of_g₃_eq h₂ h₃]

-- A period pair and its rescaling have the same `j`-invariant and are homothetic.
example (L : PeriodPair) (α : ℂˣ) (h : L.jInvariant = (L.scale α).jInvariant) :
    L.IsHomothetic (L.scale α) :=
  isHomothetic_of_jInvariant_eq h

-- Homothety from equal `j`-invariants, composed with homothety from equal lattices.
example {L L' L'' : PeriodPair} (h : L.jInvariant = L'.jInvariant)
    (h' : L'.jInvariant = L''.jInvariant) : L.IsHomothetic L'' :=
  (isHomothetic_of_jInvariant_eq h).trans (isHomothetic_of_jInvariant_eq h')

-- The modular-group statement, for the period pairs `(1, τ)`.
example (τ τ' : ℍ)
    (h : (ofTau τ τ.im_pos.ne').jInvariant = (ofTau τ' τ'.im_pos.ne').jInvariant) :
    ∃ γ : SL(2, ℤ), τ' = γ • τ :=
  exists_eq_smul_of_jInvariant_ofTau_eq τ τ' h

end PeriodPair
