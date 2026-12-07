/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.FiniteCRTOrderModulusReduction
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-!
# Unequal drops to three divisor moduli

The order-two input with coordinate `30` is taken from moduli `(8,27,5)` to
`(4,9,1)`. Independent evaluation of both paths yields `(2,3,0)`, including
the factor of modulus one.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimals
open scoped MonObj AddMonObj RingObj

namespace FiniteCRTOrderModulusReductionTest

local notation "coord" => higherInfinitesimals.ι

attribute [local instance] PointwiseRingTest.typeCommRingObj

local instance {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    IsRingHom (↾f : A ⟶ B) where
  one_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_one
  mul_hom := ConcreteCategory.ext_apply fun x ↦ f.map_mul x.1 x.2
  zero_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_zero
  add_hom := ConcreteCategory.ext_apply fun x ↦ f.map_add x.1 x.2

private def n : Fin 3 → ℕ := ![8, 27, 5]
private def m : Fin 3 → ℕ := ![4, 9, 1]
private theorem hcN : Pairwise fun i j ↦ (n i).Coprime (n j) := by
  show ∀ i j : Fin 3, i ≠ j → (n i).Coprime (n j)
  decide
private theorem divides : ∀ i, m i ∣ n i := by decide
private theorem hcM : Pairwise fun i j ↦ (m i).Coprime (m j) :=
  fun {i j} hij ↦ Nat.Coprime.of_dvd (divides i) (divides j) (hcN hij)

local notation "prodDvd" => (Finset.prod_dvd_prod_of_dvd m n (fun i _ ↦ divides i))

private abbrev A (v : Fin 3 → ℕ) := ZMod (∏ i, v i)
private abbrev B (v : Fin 3 → ℕ) (i : Fin 3) := ZMod (v i)
private abbrev D (R : Type) [RingObj (C := Type) R] := higherInfinitesimals R 2
private abbrev F (v : Fin 3 → ℕ) (i : Fin 3) := D (B v i)
private abbrev Q (v : Fin 3 → ℕ) := ∏ᶜ F v
private abbrev sourceCRT : D (A n) ≅ Q n :=
  finiteCRTOrderIso n (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) hcN 2
private abbrev targetCRT : D (A m) ≅ Q m :=
  finiteCRTOrderIso m (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) hcM 2

private def point : PUnit ⟶ D (A n) :=
  lift (A n) 2 (↾fun _ ↦ 30) (by
    apply ConcreteCategory.ext_apply
    intro _
    rw [show (2 + 1 : ℕ) = 3 from rfl, pow_succ, pow_succ, pow_one]
    change ((30 : A n) * 30) * 30 = 0
    change ((30 : ZMod 1080) * 30) * 30 = 0
    decide)

private theorem pointCoord : coord (A n) 2 (point PUnit.unit) = 30 := by
  unfold point
  exact ConcreteCategory.congr_hom (lift_ι (A n) 2 _ _) PUnit.unit

private theorem castCoord {a b : ℕ} (d : a ∣ b) (x : D (ZMod b)) :
    coord (ZMod a) 2 (orderDiskCast d 2 x) = ZMod.castHom d (ZMod a) (coord (ZMod b) 2 x) := by
  unfold orderDiskCast
  exact ConcreteCategory.congr_hom (lift_ι (ZMod a) 2 _ _) x

private abbrev productPath : D (A n) ⟶ Q m :=
  orderDiskCast prodDvd 2 ≫ targetCRT.hom

private abbrev factorPath : D (A n) ⟶ Q m :=
  sourceCRT.hom ≫ Pi.lift (fun i ↦ Pi.π (F n) i ≫ orderDiskCast (divides i) 2)

private def read (f : D (A n) ⟶ Q m) (i : Fin 3) : B m i :=
  coord (B m i) 2 (Pi.π (F m) i (f (point PUnit.unit)))

private theorem readProduct (i : Fin 3) : read productPath i = (30 : B m i) := by
  change coord (B m i) 2 (Pi.π (F m) i
    (targetCRT.hom (orderDiskCast prodDvd 2 (point PUnit.unit)))) = _
  rw [finiteCRTOrderIso_hom_coord, castCoord, pointCoord]
  exact (congrArg (ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) (B m i))
    (map_natCast (ZMod.castHom prodDvd (A m)) 30)).trans (map_natCast _ 30)

private theorem readFactors (i : Fin 3) : read factorPath i = (30 : B m i) := by
  change coord (B m i) 2 (Pi.π (F m) i (Pi.lift (fun j ↦ Pi.π (F n) j ≫
    orderDiskCast (divides j) 2) (sourceCRT.hom (point PUnit.unit)))) = _
  rw [Types.pi_lift_π_apply]
  change coord (B m i) 2 (orderDiskCast (divides i) 2 (Pi.π (F n) i
    (sourceCRT.hom (point PUnit.unit)))) = _
  rw [castCoord, finiteCRTOrderIso_hom_coord, pointCoord]
  exact (congrArg (ZMod.castHom (divides i) (B m i))
    (map_natCast (ZMod.castHom (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) (B n i)) 30)).trans
      (map_natCast _ 30)

example : read productPath 0 = 2 ∧ read productPath 1 = 3 ∧ read productPath 2 = 0 :=
  ⟨(readProduct 0).trans (by decide), (readProduct 1).trans (by decide),
    (readProduct 2).trans (by decide)⟩

example : read factorPath 0 = 2 ∧ read factorPath 1 = 3 ∧ read factorPath 2 = 0 :=
  ⟨(readFactors 0).trans (by decide), (readFactors 1).trans (by decide),
    (readFactors 2).trans (by decide)⟩

example : productPath = factorPath :=
  finiteCRTOrderIso_cast m n divides (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ ↦ rfl) hcN (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) 2

end FiniteCRTOrderModulusReductionTest
