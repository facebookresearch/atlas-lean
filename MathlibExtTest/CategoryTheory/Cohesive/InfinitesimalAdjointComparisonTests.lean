/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Cohesive.InfinitesimalAdjointData
import MathlibExtTest.CategoryTheory.Adjunction.InfinitesimalModalitiesTests

/-!
# Nonidentity comparisons and chosen adjunction units

Identity functors on the one-object category of `Multiplicative ℤ` have nonidentity natural
automorphisms and adjunction units. With pieces unit `z` and pieces comparison `z`, the comparison
with shape is `z`, the canonical discrete comparison is `z⁻¹` and the Gamma comparison is `z`;
replacing the discrete comparison by the identity would break the shape-unit equation. This is an
ordinary category diagnostic, without a topos claim.
-/

noncomputable section

open CategoryTheory Functor Limits Cohesive

namespace MathlibExtTest.InfinitesimalAdjointComparison

open MathlibExtTest.InfinitesimalModalities.Twisted

instance cohesion : CohesiveStructure C C where
  adjointString :=
    { pieces := 𝟭 C
      discrete := 𝟭 C
      globalSections := 𝟭 C
      codiscrete := 𝟭 C
      adjunctions := ⟨twistedAdjunction, Adjunction.id, Adjunction.id⟩ }
  preservesFiniteProducts_π₀ := inferInstance
  fullyFaithfulDisc := Functor.FullyFaithful.id C

def pieces : 𝟭 C ⋙ CohesiveStructure.π₀ (C := C) (D := C) ≅
    CohesiveStructure.π₀ (C := C) (D := C) :=
  Functor.rightUnitor (𝟭 C) ≪≫ zIso

theorem pieces_hom : pieces.hom.app object = (z : object ⟶ object) := by
  change z * 1 = z
  exact mul_one _

def data : InfinitesimalAdjointData (B := C) (𝟭 C) (𝟭 C) (𝟭 C) (𝟭 C) where
  adjunctions := ⟨Adjunction.id, Adjunction.id, Adjunction.id⟩
  rightFullyFaithful := Functor.FullyFaithful.id C
  leftPreservesFiniteProducts := inferInstance
  piecesComparison := pieces

theorem toShape_eq_z : data.toShape.app object = (z : object ⟶ object) := by
  have h := congr_app data.unit_toShape object
  change (𝟙 object) ≫ data.toShape.app object = twistedAdjunction.unit.app object at h
  exact (Category.id_comp _).symm.trans (h.trans twisted_unit)

-- Both the primitive comparison and the resulting unit comparison are nonidentity maps.
example : pieces.hom.app object ≠ 𝟙 object := by
  rw [pieces_hom]
  change (z : G) ≠ (1 : G)
  decide
example : data.toShape.app object ≠ 𝟙 object := by
  rw [toShape_eq_z]
  change (z : G) ≠ (1 : G)
  decide

-- The actual inverse discrete comparison round-trips, even for this nonidentity pieces map.
example :
    (InfinitesimalAdjoints.discreteComparison (Adjunction.id (C := C)) pieces).hom.app object ≫
      (InfinitesimalAdjoints.discreteComparison (Adjunction.id (C := C)) pieces).inv.app object =
        𝟙 _ := Iso.hom_inv_id_app _ _

example : data.fromFlat.app object = 𝟙 object := by
  have h := congr_app data.fromFlat_counit object
  change data.fromFlat.app object ≫ 𝟙 object = 𝟙 object at h
  exact (Category.comp_id _).symm.trans h

-- The canonical discrete comparison is `z⁻¹`: with the identity in its place, the composite
-- `z ≫ z ≫ 𝟙` would not be the shape unit `z`.
theorem discreteComparison_eq :
    (InfinitesimalAdjoints.discreteComparison (Adjunction.id (C := C)) pieces).hom.app object =
      (Inv.inv (α := G) z : object ⟶ object) := by
  have h := toShape_eq_z
  change (InfinitesimalAdjoints.infinitesimalToShape (Adjunction.id (C := C)) pieces).app object =
    z at h
  rw [InfinitesimalAdjoints.infinitesimalToShape_app] at h
  change ((show G from (InfinitesimalAdjoints.discreteComparison (Adjunction.id (C := C))
    pieces).hom.app object) * (show G from pieces.hom.app object)) *
      (show G from twistedAdjunction.unit.app object) = z at h
  rw [pieces_hom, twisted_unit, mul_assoc] at h
  change (show G from (InfinitesimalAdjoints.discreteComparison (Adjunction.id (C := C))
    pieces).hom.app object) = z⁻¹
  rw [eq_mul_inv_of_mul_eq h, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]

example :
    (InfinitesimalAdjoints.discreteComparison (Adjunction.id (C := C)) pieces).hom.app object ≠
      𝟙 object := by
  rw [discreteComparison_eq]
  change (z : G)⁻¹ ≠ (1 : G)
  decide

-- The Gamma comparison is `z`, the inverse of the discrete comparison, so that the flat comparison
-- carries the composite counit `𝟙` to the flat counit `𝟙`.
example :
    (InfinitesimalAdjoints.gammaComparison (Adjunction.id (C := C)) (Adjunction.id (C := C))
      pieces).hom.app object = (z : object ⟶ object) := by
  have h := congr_app (InfinitesimalAdjoints.flatComparisonIso_hom_comp_counit
    (Adjunction.id (C := C)) (Adjunction.id (C := C)) pieces) object
  have hd := discreteComparison_eq
  rw [NatTrans.comp_app, InfinitesimalAdjoints.flatComparisonIso_hom_app] at h
  change (1 : G) * ((show G from (InfinitesimalAdjoints.discreteComparison
    (Adjunction.id (C := C)) pieces).hom.app object) * (show G from
      (InfinitesimalAdjoints.gammaComparison (Adjunction.id (C := C)) (Adjunction.id (C := C))
        pieces).hom.app object)) = (1 : G) * 1 at h
  change (show G from (InfinitesimalAdjoints.discreteComparison (Adjunction.id (C := C))
    pieces).hom.app object) = (z : G)⁻¹ at hd
  simp only [hd, one_mul, mul_one, inv_mul_eq_one] at h
  exact h.symm

#print axioms toShape_eq_z

end MathlibExtTest.InfinitesimalAdjointComparison
