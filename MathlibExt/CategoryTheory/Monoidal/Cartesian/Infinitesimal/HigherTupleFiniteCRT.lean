/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleIndexedProductRing
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Monoidal.Types.Basic
public import Mathlib.Data.ZMod.QuotientRing

/-!
# Finite Chinese remaindering for higher tuples

The residue projections of the original finite Chinese remainder equivalence form a
limiting carrier fan. When these projections are ring-object morphisms, the native
indexed product comparison identifies higher tuples over the product modulus with the
chosen product of tuples over the individual moduli. Word equations, including words
with repeated labels, are detected factorwise.
-/

@[expose] public noncomputable section

open CategoryTheory Limits
open scoped CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

variable {ι : Type} [Fintype ι] (m : ι → ℕ)
  (hc : Pairwise fun i j ↦ (m i).Coprime (m j))

local notation "A[" m "]" => ZMod (∏ i, m i)
local notation "B[" m "," i "]" => ZMod (m i)
local notation "cast[" m "," i "]" =>
  ZMod.castHom (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) (B[m,i])

/-- The literal residue projections of the finite CRT form a limiting fan of carriers. -/
def finiteCRTCarrierIsLimit :
    IsLimit (Fan.mk A[m] (fun i ↦ ↾(cast[m,i]) : ∀ i, A[m] ⟶ B[m,i])) := by
  let e := ZMod.prodEquivPi m hc
  refine Fan.IsLimit.mk _ (fun s ↦ ↾fun x ↦ e.symm (fun i ↦ s.proj i x)) ?_ ?_
  · intro s i
    apply ConcreteCategory.ext_apply
    intro x
    change cast[m,i] (e.symm (fun j ↦ s.proj j x)) = s.proj i x
    rw [← ZMod.prodEquivPi_apply m hc, show ZMod.prodEquivPi m hc = e from rfl,
      RingEquiv.apply_symm_apply]
  · intro s f hf
    apply ConcreteCategory.ext_apply
    intro x
    apply e.injective
    change e (f x) = e (e.symm (fun j ↦ s.proj j x))
    rw [RingEquiv.apply_symm_apply]
    funext i
    exact (ZMod.prodEquivPi_apply m hc (f x) i).trans
      (ConcreteCategory.congr_hom (hf i) x)

variable [CommRingObj (C := Type) A[m]] [∀ i, CommRingObj (C := Type) (B[m,i])]
  [∀ i, IsRingHom (↾(cast[m,i]) : A[m] ⟶ B[m,i])]

private abbrev ringLeg (i : ι) : CommRingObjCat.mk A[m] ⟶ CommRingObjCat.mk B[m,i] :=
  ⟨↾(cast[m,i])⟩

local notation "F[" m "," k "," r "]" => (fun i ↦ higherInfinitesimalsTuple B[m,i] k r)

variable (k r : ℕ) [HasProduct F[m,k,r]]

/-- The native indexed tuple comparison for the original finite CRT ring equivalence.
The target is the supplied categorical product of the factor tuple loci. -/
@[no_expose]
def finiteCRTHigherTupleIso :
    higherInfinitesimalsTuple A[m] k r ≅ ∏ᶜ F[m,k,r] :=
  indexedProductRingIso k r (ringLeg m) (finiteCRTCarrierIsLimit m hc)

/-- Each factor coordinate is the literal residue of the corresponding source coordinate. -/
theorem finiteCRTHigherTupleIso_hom_coord (i : ι) (j : Fin r)
    (x : higherInfinitesimalsTuple A[m] k r) :
    coord B[m,i] k r j (Pi.π F[m,k,r] i ((finiteCRTHigherTupleIso m hc k r).hom x)) =
      cast[m,i] (coord A[m] k r j x) := by
  have h : (finiteCRTHigherTupleIso m hc k r).hom ≫ Pi.π F[m,k,r] i ≫ coord B[m,i] k r j =
      coord A[m] k r j ≫ (ringLeg m i).hom := by
    unfold finiteCRTHigherTupleIso
    rw [indexedProductRingIso_hom_π_assoc, map_coord]
  exact ConcreteCategory.congr_hom h x

/-- The inverse reconstructs each coordinate by the original inverse ring CRT. -/
theorem finiteCRTHigherTupleIso_inv_coord (j : Fin r) (x : ∏ᶜ F[m,k,r]) :
    coord A[m] k r j ((finiteCRTHigherTupleIso m hc k r).inv x) =
      (ZMod.prodEquivPi m hc).symm (fun i ↦ coord B[m,i] k r j (Pi.π F[m,k,r] i x)) := by
  apply (ZMod.prodEquivPi m hc).injective
  rw [RingEquiv.apply_symm_apply]
  funext i
  rw [ZMod.prodEquivPi_apply]
  exact ConcreteCategory.congr_hom
    (indexedProductRingIso_inv_coord_proj k r (ringLeg m) (finiteCRTCarrierIsLimit m hc) j i) x

end CategoryTheory.higherInfinitesimalsTuple
