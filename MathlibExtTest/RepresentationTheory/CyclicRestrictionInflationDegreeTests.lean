/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CyclicCharacterClasses
import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CyclicTwoFourMaps

/-!
# Degree-sensitive cyclic restriction, inflation and coefficient controls

The H1 and H2 classes are formed from their actual character/carry cochains.
C4-to-C2 restriction kills H1, but carries the nonzero H2 carry class to the
nonzero C2 carry. Inflation of that C2 H2 class is the explicit upper-bit
boundary. A nonzero noninvertible coefficient projection is checked on both
native degrees and the original restriction square.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits groupCohomology

namespace CyclicRestrictionInflationDegreeTests

private abbrev k := ZMod 2
private abbrev V := k × k
private abbrev M4 : Rep k cyclicFour := Rep.trivial k cyclicFour V
private def pLinear : V →ₗ[k] V where
  toFun x := (x.1, 0)
  map_add' x y := rfl
  map_smul' a x := rfl
private def p4 : M4 ⟶ M4 := Rep.ofHom ⟨pLinear, fun _ => rfl⟩
private abbrev x1 := cyclicCharacterClass 4 (by decide : 2 ∣ 4) (1, 1 : V)
private abbrev x2 := cyclicCarryClass (k := k) 4 (1, 1 : V)
private abbrev y2 := cyclicCarryClass (k := k) 2 (1, 1 : V)

private lemma h1_restriction_zero : map cyclicTwoSubgroup (𝟙 _) 1 x1 = 0 := by
  have hc : mapCocycles₁ cyclicTwoSubgroup (𝟙 (Rep.res cyclicTwoSubgroup M4))
      (cyclicCharacterCocycle 4 (by decide : 2 ∣ 4) (1, 1 : V)) = 0 := by
    apply Subtype.ext
    funext g
    change (ZMod.castHom (by decide : 2 ∣ 4) k) (cyclicTwoSubgroup g).toAdd • (1, 1 : V) = 0
    have h : ∀ g : cyclicTwo,
        (ZMod.castHom (by decide : 2 ∣ 4) k) (cyclicTwoSubgroup g).toAdd = 0 := by decide
    rw [h g, zero_smul]
  have h := congrArg (fun f => f (cyclicCharacterCocycle 4 (by decide : 2 ∣ 4) (1, 1 : V)))
    (H1π_comp_map cyclicTwoSubgroup (𝟙 (Rep.res cyclicTwoSubgroup M4)))
  change map cyclicTwoSubgroup (𝟙 _) 1 x1 = H1π _
    (mapCocycles₁ cyclicTwoSubgroup (𝟙 _) (cyclicCharacterCocycle 4 (by decide) (1, 1 : V))) at h
  rw [h, hc, map_zero]

private lemma h1_projection_reader :
    (H1IsoOfIsTrivial M4).hom (map (MonoidHom.id cyclicFour) p4 1 x1)
      (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 4))) = (1, 0) := by
  rw [cyclicCharacterClass_coefficient]
  exact cyclicCharacterClass_reader 4 (by decide) (1, 0 : V)
private lemma h2_projection : map (MonoidHom.id cyclicFour) p4 2 x2 =
    cyclicCarryClass (k := k) 4 (1, 0 : V) := cyclicCarryClass_coefficient 4 p4 (1, 1)

private lemma coefficient_restriction_square (n : ℕ) :
    map (MonoidHom.id cyclicFour) p4 n ≫ map cyclicTwoSubgroup (𝟙 _) n =
      map cyclicTwoSubgroup (𝟙 _) n ≫
        map (MonoidHom.id cyclicTwo) ((Rep.resFunctor cyclicTwoSubgroup).map p4) n := by
  exact (resNatTrans (k := k) (f := cyclicTwoSubgroup) n).naturality p4

private lemma projection_not_iso : ¬ IsIso p4 := by
  intro h
  let : IsIso p4 := h
  have hi := (Rep.mono_iff_injective p4).1 inferInstance
  exact (by decide : (0, 1 : V) ≠ 0) (hi (show p4.hom (0, 1) = p4.hom 0 by rfl))

example : x1 ≠ 0 := cyclicCharacterClass_nonzero 4 (by decide) _ (by decide)
example : map cyclicTwoSubgroup (𝟙 _) 1 x1 = 0 := h1_restriction_zero
example : x2 ≠ 0 := cyclicCarryClass_four_nonzero _ (by decide)
example : y2 ≠ 0 := cyclicCarryClass_two_nonzero _ (by decide)
example : map cyclicTwoSubgroup (𝟙 _) 2 x2 = y2 := cyclicCarryClass_four_restriction _
example : map cyclicTwoSubgroup (𝟙 _) 2 x2 ≠ 0 := by
  rw [cyclicCarryClass_four_restriction]
  exact cyclicCarryClass_two_nonzero _ (by decide)
example : map cyclicFourQuotient (𝟙 _) 2 y2 = 0 := cyclicCarryClass_two_inflation_zero _
example : (H1IsoOfIsTrivial M4).hom (map (MonoidHom.id cyclicFour) p4 1 x1)
    (Additive.ofMul (Multiplicative.ofAdd (1 : ZMod 4))) = (1, 0) := h1_projection_reader
example : map (MonoidHom.id cyclicFour) p4 2 x2 ≠ 0 := by
  rw [h2_projection]
  exact cyclicCarryClass_four_nonzero _ (by decide)
example : map (MonoidHom.id cyclicFour) p4 2 x2 ≠ x2 := by
  intro h
  have hk : cyclicCarryClass (k := k) 4 (0, 1 : V) = 0 := by
    have he := congrArg (fun z => z - x2) h
    rw [h2_projection] at he
    rw [← cyclicCarryClass_sub, sub_self] at he
    have hv : (1, 0 : V) - (1, 1 : V) = (0, 1) := by decide
    rw [hv] at he
    exact he
  exact cyclicCarryClass_four_nonzero _ (by decide) hk
example : ¬ IsIso p4 := projection_not_iso
example : map (MonoidHom.id cyclicFour) p4 2 ≫ map cyclicTwoSubgroup (𝟙 _) 2 =
    map cyclicTwoSubgroup (𝟙 _) 2 ≫ map (MonoidHom.id cyclicTwo)
      ((Rep.resFunctor cyclicTwoSubgroup).map p4) 2 := coefficient_restriction_square 2

end CyclicRestrictionInflationDegreeTests
