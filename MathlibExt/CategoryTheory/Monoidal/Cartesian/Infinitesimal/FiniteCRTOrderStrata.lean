/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.OrderInclusion
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Finite Chinese remaindering for scalar order disks

The Chinese remainder maps from a residue ring to its pairwise coprime factors induce
an isomorphism from the scalar order disk to the categorical product of the factor disks.
This includes the empty product, whose source ring has modulus one.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open scoped MonObj AddMonObj RingObj

namespace CategoryTheory.higherInfinitesimals

private theorem power_apply {S T : Type} [Ring S] [RingObj (C := Type) S]
    (hm : ∀ a b : S, μ[S] (a, b) = a * b) (f : T ⟶ S) (k : ℕ) (x : T) :
    (f ^ (k + 1)) x = (f x) ^ (k + 1) := by
  induction k with
  | zero => simp only [Nat.zero_add, pow_one]
  | succ k ih =>
    rw [pow_succ, Hom.mul_def]
    change μ[S] ((f ^ (k + 1)) x, f x) = _
    exact (hm _ _).trans ((congrArg (· * f x) ih).trans (pow_succ (f x) (k + 1)).symm)

private theorem diskPower {S : Type} [Ring S] [RingObj (C := Type) S]
    (hm : ∀ a b : S, μ[S] (a, b) = a * b) (hz : ∀ a : S, (0 : S ⟶ S) a = 0)
    (k : ℕ) (x : higherInfinitesimals S k) : (higherInfinitesimals.ι S k x) ^ (k + 1) = 0 := by
  have hp := comp_ι_pow S k (𝟙 (higherInfinitesimals S k))
  rw [Category.id_comp] at hp
  have hz' : (0 : higherInfinitesimals S k ⟶ S) x = 0 := by
    rw [← ConcreteCategory.congr_hom (AddMonObj.comp_zero (higherInfinitesimals.ι S k)) x]
    exact hz _
  exact (power_apply hm _ k x).symm.trans ((ConcreteCategory.congr_hom hp x).trans hz')

variable {I : Type} [Fintype I] (m : I → ℕ)

local notation "A[" m "]" => ZMod (∏ i, m i)
local notation "B[" m "," i "]" => ZMod (m i)
local notation "D" => higherInfinitesimals
local notation "coord" => higherInfinitesimals.ι
local notation "F[" m "," k "]" => (fun i ↦ D B[m,i] k)
local notation "Q[" m "," k "]" => (∏ᶜ F[m,k])

variable [RingObj (C := Type) A[m]] [∀ i, RingObj (C := Type) (B[m,i])]
variable (hm : ∀ a b : A[m], μ[A[m]] (a, b) = a * b)
variable (hz : ∀ a : A[m], (0 : A[m] ⟶ A[m]) a = 0)
variable (hmi : ∀ i (a b : B[m,i]), μ[B[m,i]] (a, b) = a * b)
variable (hzi : ∀ i (a : B[m,i]), (0 : B[m,i] ⟶ B[m,i]) a = 0)
variable (hc : Pairwise fun i j ↦ (m i).Coprime (m j))

private def forward (k : ℕ) (i : I) : D A[m] k ⟶ F[m,k] i :=
  lift (B[m,i]) k (↾fun x ↦ ZMod.prodEquivPi m hc (coord A[m] k x) i)
    (ConcreteCategory.ext_apply fun x ↦ by
      let f := Pi.evalRingHom (fun j ↦ B[m,j]) i |>.comp (ZMod.prodEquivPi m hc).toRingHom
      change ((↾fun x : D A[m] k ↦ f (coord A[m] k x)) ^ (k + 1)) x = _
      rw [power_apply (hmi i)]
      change f (coord A[m] k x) ^ (k + 1) = _
      have h : (0 : D A[m] k ⟶ B[m,i]) x = 0 := by
        rw [← ConcreteCategory.congr_hom (AddMonObj.comp_zero (↾fun _ : D A[m] k ↦ (0 : B[m,i]))) x]
        exact hzi i _
      rw [h, ← map_pow, diskPower hm hz, map_zero])

private def inverse (k : ℕ) : Q[m,k] ⟶ D A[m] k :=
  lift A[m] k (↾fun x ↦ (ZMod.prodEquivPi m hc).symm (fun i ↦ coord (B[m,i]) k (Pi.π F[m,k] i x)))
    (ConcreteCategory.ext_apply fun x ↦ by
      rw [power_apply hm]
      change ((ZMod.prodEquivPi m hc).symm
        (fun i ↦ coord (B[m,i]) k (Pi.π F[m,k] i x))) ^ (k + 1) = _
      have h : (0 : Q[m,k] ⟶ A[m]) x = 0 := by
        rw [← ConcreteCategory.congr_hom (AddMonObj.comp_zero (↾fun _ : Q[m,k] ↦ (0 : A[m]))) x]
        exact hz _
      rw [h, ← map_pow, ← map_zero (ZMod.prodEquivPi m hc).symm]
      congr 1
      funext i
      exact diskPower (hmi i) (hzi i) k _)

private theorem forward_coord (k : ℕ) (i : I) (x : D A[m] k) :
    coord (B[m,i]) k (Pi.π F[m,k] i (Pi.lift (forward m hm hz hmi hzi hc k) x)) =
      ZMod.prodEquivPi m hc (coord A[m] k x) i := by
  rw [Types.pi_lift_π_apply]
  exact ConcreteCategory.congr_hom (lift_ι (B[m,i]) k _ _) x

private theorem inverse_coord (k : ℕ) (x : Q[m,k]) :
    coord A[m] k (inverse m hm hz hmi hzi hc k x) =
      (ZMod.prodEquivPi m hc).symm (fun i ↦ coord (B[m,i]) k (Pi.π F[m,k] i x)) :=
  ConcreteCategory.congr_hom (lift_ι A[m] k _ _) x

/-- The native finite CRT induces an isomorphism from the scalar order disk of the product
modulus to the categorical product of the factor disks. -/
@[no_expose] def finiteCRTOrderIso (k : ℕ) : D A[m] k ≅ Q[m,k] where
  hom := Pi.lift (forward m hm hz hmi hzi hc k)
  inv := inverse m hm hz hmi hzi hc k
  hom_inv_id := by
    apply ConcreteCategory.ext_apply
    intro x
    apply (mono_iff_injective (coord A[m] k)).mp inferInstance
    change coord A[m] k (inverse m hm hz hmi hzi hc k
      (Pi.lift (forward m hm hz hmi hzi hc k) x)) = coord A[m] k x
    rw [inverse_coord]
    apply (ZMod.prodEquivPi m hc).injective
    rw [RingEquiv.apply_symm_apply]
    funext i
    exact forward_coord m hm hz hmi hzi hc k i x
  inv_hom_id := by
    apply Pi.hom_ext
    intro i
    apply ConcreteCategory.ext_apply
    intro x
    apply (mono_iff_injective (coord (B[m,i]) k)).mp inferInstance
    change coord (B[m,i]) k (Pi.π F[m,k] i (Pi.lift (forward m hm hz hmi hzi hc k)
      (inverse m hm hz hmi hzi hc k x))) = coord (B[m,i]) k (Pi.π F[m,k] i x)
    rw [forward_coord, inverse_coord, RingEquiv.apply_symm_apply]

/-- Each actual product projection of the forward map reduces the original disk coordinate
modulo its factor modulus. -/
theorem finiteCRTOrderIso_hom_coord (k : ℕ) (i : I) (x : D A[m] k) :
    coord (B[m,i]) k (Pi.π F[m,k] i ((finiteCRTOrderIso m hm hz hmi hzi hc k).hom x)) =
      ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) (B[m,i]) (coord A[m] k x) :=
  (forward_coord m hm hz hmi hzi hc k i x).trans (ZMod.prodEquivPi_apply m hc _ i)

/-- The inverse takes the inverse native CRT of the family of factor disk coordinates. -/
theorem finiteCRTOrderIso_inv_coord (k : ℕ) (x : Q[m,k]) :
    coord A[m] k ((finiteCRTOrderIso m hm hz hmi hzi hc k).inv x) =
      (ZMod.prodEquivPi m hc).symm (fun i ↦ coord (B[m,i]) k (Pi.π F[m,k] i x)) :=
  inverse_coord m hm hz hmi hzi hc k x

/-- The comparison commutes with the actual order inclusion and the indexed product of the
actual factor inclusions. -/
theorem finiteCRTOrderIso_orderInclusion {k l : ℕ} (hkl : k ≤ l) :
    orderInclusion A[m] hkl ≫ (finiteCRTOrderIso m hm hz hmi hzi hc l).hom =
      (finiteCRTOrderIso m hm hz hmi hzi hc k).hom ≫
        Pi.lift (fun i ↦ Pi.π F[m,k] i ≫ orderInclusion (B[m,i]) hkl) := by
  apply Pi.hom_ext
  intro i
  apply ConcreteCategory.ext_apply
  intro x
  apply (mono_iff_injective (coord (B[m,i]) l)).mp inferInstance
  let f : Q[m,k] ⟶ Q[m,l] :=
    Pi.lift (fun j ↦ Pi.π F[m,k] j ≫ orderInclusion B[m,j] hkl)
  change coord B[m,i] l (Pi.π F[m,l] i ((finiteCRTOrderIso m hm hz hmi hzi hc l).hom
    (orderInclusion A[m] hkl x))) =
      coord B[m,i] l (Pi.π F[m,l] i (f ((finiteCRTOrderIso m hm hz hmi hzi hc k).hom x)))
  dsimp only [f]
  rw [finiteCRTOrderIso_hom_coord, Types.pi_lift_π_apply]
  have hi := ConcreteCategory.congr_hom (orderInclusion_ι A[m] hkl) x
  let y := (finiteCRTOrderIso m hm hz hmi hzi hc k).hom x
  have hj := ConcreteCategory.congr_hom (orderInclusion_ι (B[m,i]) hkl) (Pi.π F[m,k] i y)
  change coord A[m] l (orderInclusion A[m] hkl x) = coord A[m] k x at hi
  change coord (B[m,i]) l (orderInclusion (B[m,i]) hkl (Pi.π F[m,k] i y)) = _ at hj
  rw [hi]
  exact (finiteCRTOrderIso_hom_coord m hm hz hmi hzi hc k i x).symm.trans hj.symm

end CategoryTheory.higherInfinitesimals
