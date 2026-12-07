/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZeroAddition

/-!
# The zero fibre of internal Frobenius in characteristic two

Squaring is an endomorphism of a commutative ring object when its global `2` is zero. Its
carrier zero fibre is the square-zero disk. On additive group objects the same fibre, with
the disk's intrinsic addition, satisfies the kernel universal property.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (fst snd)
open scoped AddMonObj RingObj CommRingObj

namespace CategoryTheory.firstOrderInfinitesimals

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (R : C) [CommRingObj R]

private theorem square_add (h₂ : (2 : 𝟙_ C ⟶ R) = 0) {T : C} (x y : T ⟶ R) :
    (x + y) * (x + y) = x * x + y * y := by
  have h := congrArg (fun z : 𝟙_ C ⟶ R ↦ CartesianMonoidalCategory.toUnit T ≫ z) h₂
  have ht : (2 : T ⟶ R) = 0 := by
    simp only [← one_add_one_eq_two, AddMonObj.comp_add, MonObj.comp_one,
      AddMonObj.comp_zero] at h ⊢
    exact h
  have hxy : x * y + x * y = 0 := by rw [← two_mul, ht, zero_mul]
  rw [add_mul, mul_add, mul_add, mul_comm y x, add_assoc, ← add_assoc (x * y), hxy, zero_add]

private theorem global_zero : (0 : 𝟙_ C ⟶ R) = AddMonObj.zero := by simp [Hom.zero_def]
private theorem global_one : (1 : 𝟙_ C ⟶ R) = MonObj.one := by simp [Hom.one_def]

private theorem square_isRingHom (h₂ : (2 : 𝟙_ C ⟶ R) = 0) :
    IsRingHom (𝟙 R * 𝟙 R) where
  zero_hom := by
    rw [← global_zero R]
    simp [MonObj.comp_mul]
  add_hom := by
    rw [MonObj.comp_mul, Category.comp_id]
    have ha : (AddMonObj.add : R ⊗ R ⟶ R) = fst R R + snd R R := by
      rw [Hom.add_def, CartesianMonoidalCategory.lift_fst_snd, Category.id_comp]
    rw [ha, square_add R h₂, AddMonObj.comp_add]
    simp [MonObj.comp_mul]
  one_hom := by
    rw [← global_one R]
    simp [MonObj.comp_mul]
  mul_hom := by
    rw [MonObj.comp_mul, Category.comp_id]
    have hm : (MonObj.mul : R ⊗ R ⟶ R) = fst R R * snd R R := by
      rw [Hom.mul_def, CartesianMonoidalCategory.lift_fst_snd, Category.id_comp]
    rw [hm, MonObj.comp_mul]
    simp [MonObj.comp_mul, mul_mul_mul_comm]

/-- Squaring, as a native endomorphism of the commutative ring object. -/
def frobenius (h₂ : (2 : 𝟙_ C ⟶ R) = 0) : CommRingObjCat.mk R ⟶ CommRingObjCat.mk R where
  hom := 𝟙 R * 𝟙 R
  isRingHom := by exact square_isRingHom R h₂

variable (h₂ : (2 : 𝟙_ C ⟶ R) = 0)

/-- On a generalized element, the native Frobenius arrow acts by squaring. -/
@[reassoc]
theorem comp_frobenius {T : C} (x : T ⟶ R) : x ≫ (frobenius R h₂).hom = x * x := by
  change x ≫ (𝟙 R * 𝟙 R) = x * x
  rw [MonObj.comp_mul, Category.comp_id]

/-- The same Frobenius arrow on the ambient additive group object. -/
def additiveFrobenius : AddGrp.mk R ⟶ AddGrp.mk R := by
  letI : IsAddMonHom (frobenius R h₂).hom := (frobenius R h₂).isRingHom.toIsAddMonHom
  exact AddGrp.ofHom (frobenius R h₂).hom

variable [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]

local notation "D" => firstOrderInfinitesimals R

/-- The carrier fork of Frobenius and the constant zero arrow, with the existing disk as
its vertex and the existing coordinate as its leg. -/
def frobeniusZeroFibre : Fork (frobenius R h₂).hom (0 : R ⟶ R) :=
  Fork.ofι (ι R) (by rw [comp_frobenius, ι_mul_ι, AddMonObj.comp_zero])

/-- The existing square-zero equalizer gives the carrier zero-fibre universal property. -/
def frobeniusZeroFibreIsLimit : IsLimit (frobeniusZeroFibre R h₂) :=
  equalizerIsEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)

/-- The vertex of any supplied limiting carrier zero-fibre fork is isomorphic to the existing
square-zero disk. Its two maps factor the two fork legs through one another. -/
def frobeniusZeroFibreIso {c : Fork (frobenius R h₂).hom (0 : R ⟶ R)} (hc : IsLimit c) :
    c.pt ≅ D :=
  isoOfIsLimit hc

/-- From a supplied zero fibre to the disk, the comparison preserves the fork leg. -/
@[reassoc (attr := simp)]
theorem frobeniusZeroFibreIso_hom_ι {c : Fork (frobenius R h₂).hom (0 : R ⟶ R)}
    (hc : IsLimit c) : (frobeniusZeroFibreIso R h₂ hc).hom ≫ ι R = c.ι :=
  isoOfIsLimit_hom_ι hc

/-- From the disk to a supplied zero fibre, the comparison preserves the disk coordinate. -/
@[reassoc (attr := simp)]
theorem frobeniusZeroFibreIso_inv_ι {c : Fork (frobenius R h₂).hom (0 : R ⟶ R)}
    (hc : IsLimit c) : (frobeniusZeroFibreIso R h₂ hc).inv ≫ c.ι = ι R :=
  isoOfIsLimit_inv_ι hc

/-- The disk coordinate, as a morphism from the intrinsic additive group of the disk to
the additive group of the ring. -/
def additiveCoordinate : @AddGrp.mk C _ _ D (addGrpObj R h₂) ⟶ AddGrp.mk R := by
  letI := addGrpObj R h₂
  letI : IsAddMonHom (ι R) :=
    { zero_hom := by
        change zero R ≫ ι R = AddMonObj.zero
        exact (zero_ι R).trans (global_zero R)
      add_hom := by
        change add R h₂ ≫ ι R = _
        rw [add_ι]
        simp [Hom.add_def] }
  exact AddGrp.ofHom (ι R)

/-- The native additive kernel fork of Frobenius, with disk addition as its group law. -/
def additiveFrobeniusKernel : KernelFork (additiveFrobenius R h₂) :=
  KernelFork.ofι (additiveCoordinate R h₂) (by
    apply AddGrp.hom_ext
    change ι R ≫ (frobenius R h₂).hom = 0
    rw [comp_frobenius, ι_mul_ι])

omit [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)] in
private theorem kernelLeg_square {A : AddGrp C} (g : A ⟶ AddGrp.mk R)
    (hg : g ≫ additiveFrobenius R h₂ = 0) : g.hom.hom * g.hom.hom = 0 := by
  have h := congrArg (fun k : A ⟶ AddGrp.mk R ↦ k.hom.hom) hg
  change g.hom.hom ≫ (frobenius R h₂).hom = 0 at h
  rwa [comp_frobenius] at h

private def kernelLift {A : AddGrp C} (g : A ⟶ AddGrp.mk R)
    (hg : g ≫ additiveFrobenius R h₂ = 0) : A ⟶ @AddGrp.mk C _ _ D (addGrpObj R h₂) := by
  let d := g.hom.hom
  have hd : d * d = 0 := kernelLeg_square R h₂ g hg
  letI := addGrpObj R h₂
  letI : IsAddMonHom (firstOrderInfinitesimals.lift d hd) :=
    { zero_hom := by
        apply firstOrderInfinitesimals.hom_ext
        rw [Category.assoc, lift_ι]
        change AddMonObj.zero ≫ d = zero R ≫ ι R
        exact (IsAddMonHom.zero_hom d).trans ((global_zero R).symm.trans (zero_ι R).symm)
      add_hom := by
        apply firstOrderInfinitesimals.hom_ext
        simp only [Category.assoc, lift_ι]
        change AddMonObj.add ≫ d = (_ ⊗ₘ _) ≫ add R h₂ ≫ ι R
        rw [add_ι, AddMonObj.comp_add]
        simp only [CartesianMonoidalCategory.tensorHom_fst_assoc,
          CartesianMonoidalCategory.tensorHom_snd_assoc, lift_ι]
        rw [Hom.add_def, CartesianMonoidalCategory.lift_fst_comp_snd_comp]
        exact IsAddMonHom.add_hom d }
  exact AddGrp.ofHom (firstOrderInfinitesimals.lift d hd)

private theorem kernelLift_coordinate {A : AddGrp C} (g : A ⟶ AddGrp.mk R)
    (hg : g ≫ additiveFrobenius R h₂ = 0) :
    (kernelLift R h₂ g hg).hom.hom ≫ ι R = g.hom.hom :=
  lift_ι g.hom.hom (kernelLeg_square R h₂ g hg)

/-- The additive kernel fork is limiting. Its lift is the original square-zero lift,
which preserves addition and zero by the monic disk coordinate. -/
@[no_expose]
def additiveFrobeniusKernelIsLimit : IsLimit (additiveFrobeniusKernel R h₂) := by
  refine KernelFork.IsLimit.ofι (additiveCoordinate R h₂)
    (additiveFrobeniusKernel R h₂).condition (fun g hg ↦ kernelLift R h₂ g hg) ?_ ?_
  · intro A g hg
    apply AddGrp.hom_ext
    exact kernelLift_coordinate R h₂ g hg
  · intro A g hg m hm
    apply AddGrp.hom_ext
    apply firstOrderInfinitesimals.hom_ext
    have h := congrArg (fun l : A ⟶ AddGrp.mk R ↦ l.hom.hom) hm
    change m.hom.hom ≫ ι R = g.hom.hom at h
    exact h.trans (kernelLift_coordinate R h₂ g hg).symm

end CategoryTheory.firstOrderInfinitesimals
