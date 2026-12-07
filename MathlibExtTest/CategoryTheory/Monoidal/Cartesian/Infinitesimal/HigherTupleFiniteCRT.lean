/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleFiniteCRT
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Two coordinates over moduli eight, twenty-seven, and one

The input `(6,42)` modulo `216` reads as `(6,2)` modulo `8` and `(6,15)` modulo
`27`. Independently supplied factor tuples `(2,6)` and `(3,9)` reconstruct
`(138,198)`. Both families have vanishing cubic words, but the mixed product in
the factor of modulus `8` survives. The modulus-one factor reads zero.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped CommRingObj RingObj

namespace HigherTupleFiniteCRTTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

local instance {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    IsRingHom (↾f : A ⟶ B) where
  one_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_one
  mul_hom := ConcreteCategory.ext_apply fun x ↦ f.map_mul x.1 x.2
  zero_hom := ConcreteCategory.ext_apply fun _ ↦ f.map_zero
  add_hom := ConcreteCategory.ext_apply fun x ↦ f.map_add x.1 x.2

private def moduli : Fin 3 → ℕ := ![8, 27, 1]
private theorem coprime : Pairwise fun i j ↦ (moduli i).Coprime (moduli j) := by
  show ∀ i j : Fin 3, i ≠ j → (moduli i).Coprime (moduli j)
  decide

private abbrev A := ZMod (∏ i, moduli i)
private abbrev B (a : Fin 3) := ZMod (moduli a)
private abbrev T := 𝟙_ Type
private abbrev locus (S : Type) [CommRing S] := higherInfinitesimalsTuple S 2 2
private abbrev factor (a : Fin 3) := locus (B a)
private abbrev compare : locus A ≅ ∏ᶜ factor := finiteCRTHigherTupleIso moduli coprime 2 2
private abbrev originalCRT := ZMod.prodEquivPi moduli coprime
private abbrev residue (a : Fin 3) : A →+* B a :=
  ZMod.castHom (Finset.dvd_prod_of_mem moduli (Finset.mem_univ a)) _

private def lifted {S : Type} [CommRing S] (v : Fin 2 → S)
    (h : ∀ i j l, v i * v j * v l = 0) : T ⟶ locus S :=
  higherInfinitesimalsTuple.lift S 2 2 (fun i ↦ ↾fun _ ↦ v i) (fun w ↦ by
    rw [Fin.prod_univ_three]
    apply ConcreteCategory.ext_apply
    intro _
    exact h (w 0) (w 1) (w 2))

private theorem lifted_coord {S : Type} [CommRing S] (v : Fin 2 → S)
    (h : ∀ i j l, v i * v j * v l = 0) (j : Fin 2) :
    (lifted v h ≫ coord S 2 2 j) PUnit.unit = v j := by
  unfold lifted
  rw [lift_coord]
  rfl

private def input (j : Fin 2) : ℕ := ![6, 42] j
private def source : T ⟶ locus A := lifted (fun j ↦ (input j : A)) (by decide)

private def forwardRead (a : Fin 3) (j : Fin 2) : B a :=
  (source ≫ compare.hom ≫ Pi.π factor a ≫ coord (B a) 2 2 j) PUnit.unit

private theorem forward_read (a : Fin 3) (j : Fin 2) : forwardRead a j = (input j : B a) := by
  unfold forwardRead compare finiteCRTHigherTupleIso
  rw [indexedProductRingIso_hom_π_assoc, map_coord]
  have h : (source ≫ coord A 2 2 j) PUnit.unit = (input j : A) := lifted_coord _ _ j
  change residue a ((source ≫ coord A 2 2 j) PUnit.unit) = _
  rw [h]
  exact map_natCast (residue a) (input j)

example : forwardRead 0 0 = 6 ∧ forwardRead 0 1 = 2 ∧
    forwardRead 1 0 = 6 ∧ forwardRead 1 1 = 15 ∧
    forwardRead 2 0 = 0 ∧ forwardRead 2 1 = 0 := by
  simp only [forward_read]
  decide

private def suppliedValue (a : Fin 3) (j : Fin 2) : B a :=
  if j = 0 then (![2, 3, 0] : Fin 3 → ℕ) a else (![6, 9, 0] : Fin 3 → ℕ) a

private theorem suppliedWords : ∀ a : Fin 3, ∀ i j l : Fin 2,
    suppliedValue a i * suppliedValue a j * suppliedValue a l = 0 := by decide

private def supplied : T ⟶ ∏ᶜ factor :=
  Pi.lift (fun a ↦ lifted (suppliedValue a) (suppliedWords a))

private def inverseRead (j : Fin 2) : A := (supplied ≫ compare.inv ≫ coord A 2 2 j) PUnit.unit

private theorem inverse_residue (a : Fin 3) (j : Fin 2) :
    residue a (inverseRead j) = suppliedValue a j := by
  change (supplied ≫ compare.inv ≫ coord A 2 2 j ≫ ↾(residue a)) PUnit.unit = _
  unfold compare finiteCRTHigherTupleIso
  rw [indexedProductRingIso_inv_coord_proj, supplied, Pi.lift_comp_π_assoc]
  exact lifted_coord _ _ j

private def reconstructed (j : Fin 2) : ℕ := ![138, 198] j

private theorem inverse_read (j : Fin 2) : inverseRead j = (reconstructed j : A) := by
  apply originalCRT.injective
  funext a
  rw [ZMod.prodEquivPi_apply, ZMod.prodEquivPi_apply]
  exact (inverse_residue a j).trans
    (((by decide : ∀ a j, suppliedValue a j = (reconstructed j : B a)) a j).trans
      (map_natCast (residue a) (reconstructed j)).symm)

example : inverseRead 0 = 138 ∧ inverseRead 1 = 198 := ⟨inverse_read 0, inverse_read 1⟩

example : residue 0 (inverseRead 0) = 2 ∧ residue 0 (inverseRead 1) = 6 ∧
    residue 1 (inverseRead 0) = 3 ∧ residue 1 (inverseRead 1) = 9 ∧
    residue 2 (inverseRead 0) = 0 ∧ residue 2 (inverseRead 1) = 0 := by
  simp only [inverse_residue]
  decide

example : residue 0 (inverseRead 0 * inverseRead 1) = 4 := by
  rw [map_mul, inverse_residue, inverse_residue]
  decide

example : inverseRead 0 * inverseRead 1 * inverseRead 0 = 0 := by
  have h := prod_coord A 2 2 (supplied ≫ compare.inv) (![0, 1, 0] : Fin 3 → Fin 2)
  rw [Fin.prod_univ_three] at h
  exact ConcreteCategory.congr_hom h PUnit.unit

private abbrev emptyModuli : Empty → ℕ := Empty.elim
private abbrev emptyFactor (a : Empty) := locus (ZMod (emptyModuli a))
private theorem emptyCoprime : Pairwise fun i j ↦ (emptyModuli i).Coprime (emptyModuli j) :=
  fun {i} _ ↦ i.elim

private abbrev emptyCompare := finiteCRTHigherTupleIso emptyModuli emptyCoprime 2 2
private def emptyPoint : T ⟶ ∏ᶜ emptyFactor := Pi.lift (fun a ↦ a.elim)

example (j : Fin 2) :
    (emptyPoint ≫ emptyCompare.inv ≫ coord (ZMod (∏ a, emptyModuli a)) 2 2 j) PUnit.unit = 0 := by
  have h : (∏ a, emptyModuli a) = 1 := Finset.prod_empty
  have : Subsingleton (ZMod (∏ a, emptyModuli a)) := by rw [h]; infer_instance
  exact Subsingleton.elim _ _

end HigherTupleFiniteCRTTest
