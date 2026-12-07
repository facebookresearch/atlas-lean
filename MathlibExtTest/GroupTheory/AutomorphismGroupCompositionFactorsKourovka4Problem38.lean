/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AutomorphismGroupCompositionFactorsKourovka4Problem38
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Tests for Kourovka 4.38

Two corollaries of `everySimpleGroupCompositionFactorOfAutClassTwo_holds`, each applied to a
concrete simple group:

* the prime is odd, since a group of exponent `2` is abelian; applied to the cyclic group of
  order `2`, where the prime therefore differs from the order of `S`;
* for a non-abelian finite simple group `S`, there is a finite group of prime exponent and
  nilpotency class exactly `2` whose automorphism group is not solvable; applied to the
  alternating group on `Fin 5`.
-/

public section

namespace MathlibExtTest.GroupTheory.AutomorphismGroupCompositionFactorsKourovka4Problem38

open MathlibExt.GroupTheory.AutomorphismGroupCompositionFactorsKourovka4Problem38Wanted
open MathlibExt.GroupTheory.UpperCompositionFactorsKourovka11Problem57Wanted

/-- The prime in Kourovka 4.38 is odd: a group of exponent `2` is abelian, so its lower central
series vanishes at `γ₂`. -/
theorem exists_odd_prime (S : Type) [Group S] [Finite S] [IsSimpleGroup S] :
    ∃ (p : ℕ) (G : Type) (_ : Group G) (_ : Finite G), p.Prime ∧ p ≠ 2 ∧
      (∀ g : G, g ^ p = 1) ∧ IsCompositionFactor S (MulAut G) := by
  obtain ⟨p, G, _, _, hp, hexp, -, hne, hcf⟩ :=
    everySimpleGroupCompositionFactorOfAutClassTwo_holds S inferInstance
  refine ⟨p, G, inferInstance, inferInstance, hp, ?_, hexp, hcf⟩
  rintro rfl
  apply hne
  rw [Subgroup.lowerCentralSeries_one_eq_bot_iff]
  exact ⟨⟨fun a b => (Commute.of_orderOf_dvd_two (fun g => orderOf_dvd_of_pow_eq_one (hexp g))
    a b).eq⟩⟩

/-- For a non-abelian finite simple group `S`, there is a finite group of prime exponent and
nilpotency class exactly `2` whose automorphism group is not solvable. -/
theorem exists_not_isSolvable (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
    (hS : ∃ a b : S, a * b ≠ b * a) :
    ∃ (p : ℕ) (G : Type) (_ : Group G) (_ : Finite G), p.Prime ∧ (∀ g : G, g ^ p = 1) ∧
      (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥ ∧ (⊤ : Subgroup G).lowerCentralSeries 1 ≠ ⊥ ∧
      ¬Group.IsSolvable (MulAut G) := by
  obtain ⟨p, G, _, _, hp, hexp, h2, h1, H, -, f, hf⟩ :=
    everySimpleGroupCompositionFactorOfAutClassTwo_holds S inferInstance
  refine ⟨p, G, inferInstance, inferInstance, hp, hexp, h2, h1, fun hsol => ?_⟩
  have : Group.IsSolvable S := Group.isSolvable_of_surjective hf
  obtain ⟨a, b, hab⟩ := hS
  exact hab (IsSimpleGroup.comm_iff_isSolvable.2 this a b)

/-- The cyclic group of order `2` is a composition factor of the automorphism group of a finite
group of odd prime exponent. -/
example : ∃ (p : ℕ) (G : Type) (_ : Group G) (_ : Finite G), p.Prime ∧ p ≠ 2 ∧
    (∀ g : G, g ^ p = 1) ∧ IsCompositionFactor (Multiplicative (ZMod 2)) (MulAut G) := by
  have : IsSimpleGroup (Multiplicative (ZMod 2)) := isSimpleGroup_of_prime_card (p := 2) (by simp)
  exact exists_odd_prime _

/-- The automorphism group of a finite class-two group of prime exponent can be non-solvable: take
the alternating group on `Fin 5`. -/
example : ∃ (p : ℕ) (G : Type) (_ : Group G) (_ : Finite G), p.Prime ∧ (∀ g : G, g ^ p = 1) ∧
    (⊤ : Subgroup G).lowerCentralSeries 2 = ⊥ ∧ (⊤ : Subgroup G).lowerCentralSeries 1 ≠ ⊥ ∧
    ¬Group.IsSolvable (MulAut G) := by
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  exact exists_not_isSolvable (alternatingGroup (Fin 5))
    ⟨⟨Equiv.swap 0 1 * Equiv.swap 1 2, by simp [Equiv.Perm.mem_alternatingGroup]⟩,
      ⟨Equiv.swap 0 1 * Equiv.swap 3 4, by simp [Equiv.Perm.mem_alternatingGroup]⟩, by decide⟩

end MathlibExtTest.GroupTheory.AutomorphismGroupCompositionFactorsKourovka4Problem38

end
