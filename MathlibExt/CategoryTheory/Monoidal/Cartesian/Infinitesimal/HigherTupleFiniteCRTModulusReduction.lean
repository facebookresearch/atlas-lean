/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFiniteCRT

/-!
# Modulus reduction for finite CRT of higher tuples

For a finite pairwise coprime family of moduli, choose a divisor at each label. The
original indexed CRT tuple comparison commutes with reduction of the product modulus
and the product of the individual reductions. The reductions act by the native
ring maps, preserving all word equations, including repeated-coordinate words.
-/

@[expose] public noncomputable section

open CategoryTheory Limits
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

/-- Reduce a native higher tuple by the literal ring cast along a divisibility of moduli. -/
abbrev zmodHigherTupleCast {a b : ℕ} [CommRingObj (C := Type) (ZMod a)]
    [CommRingObj (C := Type) (ZMod b)] (d : a ∣ b)
    [IsRingHom (↾(ZMod.castHom d (ZMod a)) : ZMod b ⟶ ZMod a)] (k r : ℕ) :
    higherInfinitesimalsTuple (ZMod b) k r ⟶ higherInfinitesimalsTuple (ZMod a) k r :=
  map k r (⟨↾(ZMod.castHom d (ZMod a))⟩ : CommRingObjCat.mk (ZMod b) ⟶
    CommRingObjCat.mk (ZMod a))

variable {I : Type} [Fintype I] (m n : I → ℕ) (d : ∀ i, m i ∣ n i)

local notation "A[" m "]" => ZMod (∏ i, m i)
local notation "B[" m "," i "]" => ZMod (m i)
local notation "F[" m "," k "," r "]" => (fun i ↦ higherInfinitesimalsTuple B[m,i] k r)
local notation "productDvd[" m "," n "," d "]" =>
  (Finset.prod_dvd_prod_of_dvd m n (fun i _ ↦ d i))
local notation "projectionDvd[" m "," i "]" => (Finset.dvd_prod_of_mem m (Finset.mem_univ i))

variable [CommRingObj (C := Type) A[n]] [CommRingObj (C := Type) A[m]]
  [∀ i, CommRingObj (C := Type) (B[n,i])] [∀ i, CommRingObj (C := Type) (B[m,i])]
  [∀ i, IsRingHom (↾(ZMod.castHom projectionDvd[n,i] (B[n,i])) : A[n] ⟶ B[n,i])]
  [∀ i, IsRingHom (↾(ZMod.castHom projectionDvd[m,i] (B[m,i])) : A[m] ⟶ B[m,i])]
  [IsRingHom (↾(ZMod.castHom productDvd[m,n,d] (A[m])) : A[n] ⟶ A[m])]
  [∀ i, IsRingHom (↾(ZMod.castHom (d i) (B[m,i])) : B[n,i] ⟶ B[m,i])]

/-- The native higher-tuple CRT comparison commutes with reduction to the divisor moduli.
The target moduli inherit pairwise coprimeness from the original moduli. -/
theorem finiteCRTHigherTupleIso_cast (hc : Pairwise fun i j ↦ (n i).Coprime (n j))
    (k r : ℕ) [HasProduct F[n,k,r]] [HasProduct F[m,k,r]] :
    zmodHigherTupleCast productDvd[m,n,d] k r ≫ (finiteCRTHigherTupleIso m (by
      intro i j hij
      exact Nat.Coprime.of_dvd (d i) (d j) (hc hij)) k r).hom =
    (finiteCRTHigherTupleIso n hc k r).hom ≫
      Limits.Pi.map (f := F[n,k,r]) (g := F[m,k,r]) (fun i ↦ zmodHigherTupleCast (d i) k r) := by
  let hm : Pairwise fun i j ↦ (m i).Coprime (m j) :=
    fun {_ _} hij ↦ Nat.Coprime.of_dvd (d _) (d _) (hc hij)
  apply Pi.hom_ext
  intro i
  apply hom_ext B[m,i] k r
  intro j
  simp only [Category.assoc, Limits.Pi.map_π_assoc]
  apply ConcreteCategory.ext_apply
  intro x
  have cast_coord {a b : ℕ} [CommRingObj (C := Type) (ZMod a)]
      [CommRingObj (C := Type) (ZMod b)] (h : a ∣ b)
      [IsRingHom (↾(ZMod.castHom h (ZMod a)) : ZMod b ⟶ ZMod a)]
      (z : higherInfinitesimalsTuple (ZMod b) k r) :
      coord (ZMod a) k r j (zmodHigherTupleCast h k r z) =
        ZMod.castHom h (ZMod a) (coord (ZMod b) k r j z) :=
    ConcreteCategory.congr_hom (map_coord k r
      (⟨↾(ZMod.castHom h (ZMod a))⟩ : CommRingObjCat.mk (ZMod b) ⟶
        CommRingObjCat.mk (ZMod a)) j) z
  change coord B[m,i] k r j (Pi.π F[m,k,r] i
      ((finiteCRTHigherTupleIso m hm k r).hom (zmodHigherTupleCast productDvd[m,n,d] k r x))) =
    coord B[m,i] k r j (zmodHigherTupleCast (d i) k r
      (Pi.π F[n,k,r] i ((finiteCRTHigherTupleIso n hc k r).hom x)))
  rw [finiteCRTHigherTupleIso_hom_coord, cast_coord, cast_coord,
    finiteCRTHigherTupleIso_hom_coord]
  let left := (ZMod.castHom projectionDvd[m,i] B[m,i]).comp
    (ZMod.castHom productDvd[m,n,d] A[m])
  let right := (ZMod.castHom (d i) B[m,i]).comp (ZMod.castHom projectionDvd[n,i] B[n,i])
  exact congrArg (fun f : A[n] →+* B[m,i] ↦ f (coord A[n] k r j x))
    (RingHom.ext_zmod left right)

end CategoryTheory.higherInfinitesimalsTuple
