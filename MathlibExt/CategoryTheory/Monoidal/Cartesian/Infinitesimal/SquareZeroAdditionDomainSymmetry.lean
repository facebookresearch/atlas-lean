/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroAdditionDomain

/-!
# Swap and diagonal of the partial disk addition domain

The native swap lifts to the zero pullback of the doubled product coordinate and
preserves the induced disk addition. The native diagonal lands in that pullback;
its image under disk addition doubles the disk coordinate.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (fst snd toUnit toUnit_unique)
open scoped AddMonObj CommRingObj RingObj

namespace CategoryTheory.firstOrderInfinitesimals

universe u v

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]
  [HasPullback (doubledProductCoord R) (0 : 𝟙_ C ⟶ R)]

local notation "D" => firstOrderInfinitesimals R
local notation "P" => additionDomain R
local notation "p₁" => pullback.fst (doubledProductCoord R) (0 : 𝟙_ C ⟶ R)
local notation "swap" => Iso.hom (β_ D D)
local notation "diag" => CartesianMonoidalCategory.lift (𝟙 D) (𝟙 D)

omit [HasPullback (doubledProductCoord R) (0 : 𝟙_ C ⟶ R)] in
private theorem swap_sum : swap ≫ carrierSum R = carrierSum R := by
  simp only [carrierSum, AddMonObj.comp_add, CartesianMonoidalCategory.braiding_hom_fst_assoc,
    CartesianMonoidalCategory.braiding_hom_snd_assoc]
  exact add_comm _ _

omit [HasPullback (doubledProductCoord R) (0 : 𝟙_ C ⟶ R)] in
private theorem swap_double : swap ≫ doubledProductCoord R = doubledProductCoord R := by
  rw [← comp_carrierSum_mul_self, swap_sum]
  simpa only [Category.id_comp] using comp_carrierSum_mul_self R (𝟙 (D ⊗ D))

/-- The native swap of the two disks lifts to a self-inverse isomorphism of the addition domain. -/
@[no_expose]
def additionDomainSwap : P ≅ P := by
  let s : P ⟶ P := pullback.lift (p₁ ≫ swap) (toUnit P) (by
    rw [Category.assoc, swap_double, pullback.condition, AddMonObj.comp_zero, AddMonObj.comp_zero])
  have hs : s ≫ p₁ = p₁ ≫ swap := pullback.lift_fst _ _ _
  have hs₂ : s ≫ s = 𝟙 P := by
    apply pullback.hom_ext
    · rw [Category.assoc, hs, ← Category.assoc, hs, Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [Category.assoc, CartesianMonoidalCategory.braiding_hom_fst,
          CartesianMonoidalCategory.braiding_hom_snd]
    · exact toUnit_unique _ _
  exact ⟨s, s, hs₂, hs₂⟩

/-- Both directions project to the literal swap of the native disk pair. -/
theorem additionDomainSwap_fst : (additionDomainSwap R).hom ≫ p₁ = p₁ ≫ swap ∧
    (additionDomainSwap R).inv ≫ p₁ = p₁ ≫ swap := by
  unfold additionDomainSwap
  exact ⟨pullback.lift_fst _ _ _, pullback.lift_fst _ _ _⟩

/-- The disk addition is invariant under the lifted swap. -/
theorem additionDomainSwap_add : (additionDomainSwap R).hom ≫ additionDomainAdd R =
    additionDomainAdd R := by
  apply firstOrderInfinitesimals.hom_ext
  rw [Category.assoc, additionDomainAdd_ι, ← Category.assoc, (additionDomainSwap_fst R).1,
    Category.assoc, swap_sum]

omit [HasPullback (doubledProductCoord R) (0 : 𝟙_ C ⟶ R)] in
private theorem diag_sum : diag ≫ carrierSum R = ι R + ι R := by
  simp [carrierSum, AddMonObj.comp_add]

omit [HasPullback (doubledProductCoord R) (0 : 𝟙_ C ⟶ R)] in
private theorem diag_double : diag ≫ doubledProductCoord R = 0 := by
  rw [← comp_carrierSum_mul_self, diag_sum]
  simp only [add_mul, mul_add, ι_mul_ι, add_zero]

/-- The native disk diagonal factors through the addition domain. -/
@[no_expose]
def additionDomainDiagonal : D ⟶ P :=
  pullback.lift diag (toUnit D) (by rw [diag_double, AddMonObj.comp_zero])

/-- The inclusion of the domain sends this map to the literal native diagonal. -/
@[reassoc]
theorem additionDomainDiagonal_fst : additionDomainDiagonal R ≫ p₁ = diag := by
  unfold additionDomainDiagonal
  rw [pullback.lift_fst]

/-- On the diagonal, the actual disk addition doubles the disk coordinate. -/
theorem additionDomainDiagonal_add_ι :
    additionDomainDiagonal R ≫ additionDomainAdd R ≫ ι R = ι R + ι R := by
  rw [additionDomainAdd_ι, ← Category.assoc, additionDomainDiagonal_fst, diag_sum]

end CategoryTheory.firstOrderInfinitesimals
