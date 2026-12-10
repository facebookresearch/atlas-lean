/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.EisensteinCongruentProduct

open UpperHalfPlane CongruenceSubgroup ModularFormClass MetaMathlibExt

-- `E_4 ≡ 1` modulo the maximal ideal of a local subring `O` of `ℂ` whose maximal ideal contains
-- `3`: every coefficient of `q^m`, `m > 0`, lies in that maximal ideal. (Every subring of `ℂ`
-- contains `3`; the hypothesis is that `3` is not a unit of `O`.)
example (O : Subring ℂ) [IsLocalRing O] (h3 : ((3 : ℕ) : O) ∈ IsLocalRing.maximalIdeal O) :
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    ∀ m : ℕ, 0 < m → ∃ y ∈ IsLocalRing.maximalIdeal O,
      (y : ℂ) = qCoeff (ModularForm.E (k := 4) (by norm_num)) m :=
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  (eisenstein_congruent_mul 3 (n := 4) (by norm_num) (by decide) (by norm_num) O h3).1.2

-- In a local subring `O` of `ℂ` whose maximal ideal contains the prime `ℓ = 5`, an integer prime
-- to `ℓ` (here `2`) is a unit.
example (O : Subring ℂ) [IsLocalRing O] (h5 : ((5 : ℕ) : O) ∈ IsLocalRing.maximalIdeal O) :
    IsUnit ((2 : ℕ) : O) :=
  isUnit_natCast_of_not_dvd O Nat.prime_five h5 (by norm_num)
