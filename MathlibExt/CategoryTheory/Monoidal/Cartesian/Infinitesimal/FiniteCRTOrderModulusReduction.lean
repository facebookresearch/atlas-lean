/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.FiniteCRTOrderStrata

/-!
# Modulus reduction and finite CRT of scalar order disks

Choose a divisor of each member of a finite pairwise coprime family of moduli. Reducing
at the product modulus and then applying the original finite CRT gives the same native
order-disk map as applying CRT first and reducing each factor. Both CRT comparisons use
the original ring equivalences. Modulus-one factors and the empty family are allowed.
-/

@[expose] public noncomputable section

open CategoryTheory Limits
open scoped MonObj AddMonObj RingObj

namespace CategoryTheory.higherInfinitesimals

local notation "coord" => higherInfinitesimals.ι

/-- Divisibility at each factor gives divisibility of the product moduli. -/
theorem finiteCRTModulus_dvd {I : Type} [Fintype I] {m n : I → ℕ} (h : ∀ i, m i ∣ n i) :
    (∏ i, m i) ∣ ∏ i, n i := Finset.prod_dvd_prod_of_dvd m n (fun i _ ↦ h i)

/-- Lift literal modulus reduction through the actual power equalizers. -/
def orderDiskCast {m n : ℕ} [RingObj (C := Type) (ZMod n)] [RingObj (C := Type) (ZMod m)]
    (h : m ∣ n) [IsRingHom (↾(ZMod.castHom h (ZMod m)) : ZMod n ⟶ ZMod m)] (k : ℕ) :
    higherInfinitesimals (ZMod n) k ⟶ higherInfinitesimals (ZMod m) k :=
  lift (ZMod m) k (coord (ZMod n) k ≫ ↾ZMod.castHom h (ZMod m)) (by
    have hz := comp_ι_pow (ZMod n) k (𝟙 (higherInfinitesimals (ZMod n) k))
    rw [Category.id_comp] at hz
    rw [← MonObj.pow_comp, hz, AddMonObj.zero_comp])

/-- The coordinate readout of the native disk reduction is the ring cast itself. -/
@[reassoc]
theorem orderDiskCast_coord {m n : ℕ} [RingObj (C := Type) (ZMod n)] [RingObj (C := Type) (ZMod m)]
    (h : m ∣ n) [IsRingHom (↾(ZMod.castHom h (ZMod m)) : ZMod n ⟶ ZMod m)] (k : ℕ) :
    orderDiskCast h k ≫ coord (ZMod m) k = coord (ZMod n) k ≫ ↾ZMod.castHom h (ZMod m) :=
  lift_ι (ZMod m) k _ _

variable {I : Type} [Fintype I] (m n : I → ℕ) (h : ∀ i, m i ∣ n i)

local notation "A[" m "]" => ZMod (∏ i, m i)
local notation "B[" m "," i "]" => ZMod (m i)
local notation "F[" m "," k "]" => (fun i ↦ higherInfinitesimals B[m,i] k)
local notation "Q[" m "," k "]" => (∏ᶜ F[m,k])

/-- The two routes in the original ring CRT square agree on each factor. -/
theorem finiteCRT_cast_apply
    (hm : Pairwise fun i j ↦ (m i).Coprime (m j))
    (hn : Pairwise fun i j ↦ (n i).Coprime (n j)) (a : A[n]) (i : I) :
    ZMod.prodEquivPi m hm (ZMod.castHom (finiteCRTModulus_dvd h) A[m] a) i =
      ZMod.castHom (h i) B[m,i] (ZMod.prodEquivPi n hn a i) := by
  rw [ZMod.prodEquivPi_apply, ZMod.prodEquivPi_apply]
  let left := (ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) B[m,i]).comp
    (ZMod.castHom (finiteCRTModulus_dvd h) A[m])
  let right := (ZMod.castHom (h i) B[m,i]).comp
    (ZMod.castHom (Finset.dvd_prod_of_mem n (Finset.mem_univ i)) B[n,i])
  exact congrArg (fun f : A[n] →+* B[m,i] ↦ f a) (RingHom.ext_zmod left right)

variable [RingObj (C := Type) A[n]] [RingObj (C := Type) A[m]]
  [∀ i, RingObj (C := Type) (ZMod (n i))] [∀ i, RingObj (C := Type) (ZMod (m i))]
  [IsRingHom (↾(ZMod.castHom (finiteCRTModulus_dvd h) (ZMod (∏ i, m i))) :
    ZMod (∏ i, n i) ⟶ ZMod (∏ i, m i))]
  [∀ i, IsRingHom (↾(ZMod.castHom (h i) (ZMod (m i))) : ZMod (n i) ⟶ ZMod (m i))]

/-- The native finite CRT order-disk comparison commutes with product and factor modulus
reductions. The scalar and factor ring-object structures must support the indicated casts. -/
theorem finiteCRTOrderIso_cast
    (hmulN : ∀ a b : A[n], μ[A[n]] (a, b) = a * b)
    (hzeroN : ∀ a : A[n], (0 : A[n] ⟶ A[n]) a = 0)
    (hmulNi : ∀ i (a b : B[n,i]), μ[B[n,i]] (a, b) = a * b)
    (hzeroNi : ∀ i (a : B[n,i]), (0 : B[n,i] ⟶ B[n,i]) a = 0)
    (hcN : Pairwise fun i j ↦ (n i).Coprime (n j))
    (hmulM : ∀ a b : A[m], μ[A[m]] (a, b) = a * b)
    (hzeroM : ∀ a : A[m], (0 : A[m] ⟶ A[m]) a = 0)
    (hmulMi : ∀ i (a b : B[m,i]), μ[B[m,i]] (a, b) = a * b)
    (hzeroMi : ∀ i (a : B[m,i]), (0 : B[m,i] ⟶ B[m,i]) a = 0)
    (hcM : Pairwise fun i j ↦ (m i).Coprime (m j)) (k : ℕ) :
    orderDiskCast (finiteCRTModulus_dvd h) k ≫
        (finiteCRTOrderIso m hmulM hzeroM hmulMi hzeroMi hcM k).hom =
      (finiteCRTOrderIso n hmulN hzeroN hmulNi hzeroNi hcN k).hom ≫
        Pi.lift (fun i ↦ Pi.π F[n,k] i ≫ orderDiskCast (h i) k) := by
  apply Pi.hom_ext
  intro i
  apply ConcreteCategory.ext_apply
  intro x
  apply (mono_iff_injective (coord (B[m,i]) k)).mp inferInstance
  let before := (finiteCRTOrderIso n hmulN hzeroN hmulNi hzeroNi hcN k).hom
  let after := (finiteCRTOrderIso m hmulM hzeroM hmulMi hzeroMi hcM k).hom
  change coord B[m,i] k (Pi.π F[m,k] i (after (orderDiskCast (finiteCRTModulus_dvd h) k x))) =
    coord B[m,i] k (Pi.π F[m,k] i
      (Pi.lift (fun j ↦ Pi.π F[n,k] j ≫ orderDiskCast (h j) k) (before x)))
  have step (a b : ℕ) (d : a ∣ b) [RingObj (C := Type) (ZMod a)]
      [RingObj (C := Type) (ZMod b)]
      [IsRingHom (↾(ZMod.castHom d (ZMod a)) : ZMod b ⟶ ZMod a)]
      (y : higherInfinitesimals (ZMod b) k) :
      coord (ZMod a) k (orderDiskCast d k y) = ZMod.castHom d (ZMod a) (coord (ZMod b) k y) :=
    ConcreteCategory.congr_hom (orderDiskCast_coord d k) y
  rw [Types.pi_lift_π_apply]
  change coord B[m,i] k (Pi.π F[m,k] i (after (orderDiskCast (finiteCRTModulus_dvd h) k x))) =
    coord B[m,i] k (orderDiskCast (h i) k (Pi.π F[n,k] i (before x)))
  unfold after before
  rw [finiteCRTOrderIso_hom_coord, step, step, finiteCRTOrderIso_hom_coord]
  simpa only [ZMod.prodEquivPi_apply] using finiteCRT_cast_apply m n h hcM hcN (coord A[n] k x) i

end CategoryTheory.higherInfinitesimals
