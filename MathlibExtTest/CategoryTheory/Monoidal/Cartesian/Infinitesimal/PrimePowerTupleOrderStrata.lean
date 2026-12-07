/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.PrimePowerTupleOrderStrata
import MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-! Modulo sixteen, the order-three tuple ideal is `(2)`. Mixed products of length two
can survive even though every word of length four vanishes. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory higherInfinitesimalsTuple
open scoped MonObj RingObj

namespace PrimePowerTupleOrderStrataTest

attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev A := ZMod (2 ^ 4)
private abbrev D (k : ℕ) := higherInfinitesimalsTuple A k 2
private abbrev J : Ideal A := Ideal.span { ((2 : ℕ) : A) ^ (4 ⌈/⌉ (3 + 1)) }
private abbrev F (_ : Fin 2) := (J : Type)
private abbrev Q := ∏ᶜ F

private abbrev comparison : D 3 ≅ Q :=
  primePowerTupleIdealIso (fun _ _ ↦ rfl) (fun _ ↦ rfl) Nat.prime_two (by decide) 3 2

private theorem productAt {T : Type} (k : ℕ) (f : Fin (k + 1) → (T ⟶ A)) (t : T) :
    (∏ i, f i) t = ∏ i, f i t := by
  induction k with
  | zero => rw [Fin.prod_univ_one, Fin.prod_univ_one]
  | succ k ih =>
    rw [Fin.prod_univ_succ f, Fin.prod_univ_succ (fun j ↦ f j t)]
    change f 0 t * (∏ j : Fin (k + 1), f j.succ) t = _
    rw [ih]

private def firstTuple : Fin 2 → A := ![2, 6]
private theorem firstWords : ∀ w : Fin 4 → Fin 2, (∏ j, firstTuple (w j)) = 0 := by decide
private def direct : PUnit ⟶ D 3 :=
  lift A 3 2 (fun i ↦ ↾fun _ ↦ firstTuple i) (fun w ↦ ConcreteCategory.ext_apply fun t ↦ by
    rw [productAt]
    exact firstWords w)

private theorem directCoord (i : Fin 2) : coord A 3 2 i (direct PUnit.unit) = firstTuple i :=
  ConcreteCategory.congr_hom (lift_coord A 3 2 _ _ i) PUnit.unit

private theorem readForward (i : Fin 2) :
    (Pi.π F i (comparison.hom (direct PUnit.unit))).val = firstTuple i := by
  unfold comparison primePowerTupleIdealIso
  rw [Types.pi_lift_π_apply]
  exact directCoord i

-- The actual factor projections of the forward lift read distinct residues.
example : (Pi.π F 0 (comparison.hom (direct PUnit.unit))).val = 2 ∧
    (Pi.π F 1 (comparison.hom (direct PUnit.unit))).val = 6 ∧
    (Pi.π F 0 (comparison.hom (direct PUnit.unit))).val *
      (Pi.π F 1 (comparison.hom (direct PUnit.unit))).val = 12 := by
  rw [readForward, readForward]
  decide

private def factorValues : Fin 2 → J :=
  ![⟨2, Ideal.mem_span_singleton.mpr ⟨1, by decide⟩⟩,
    ⟨10, Ideal.mem_span_singleton.mpr ⟨5, by decide⟩⟩]
private def independent : PUnit ⟶ Q := Pi.lift (fun i ↦ ↾fun _ ↦ factorValues i)

private theorem readInverse (i : Fin 2) :
    coord A 3 2 i (comparison.inv (independent PUnit.unit)) = (factorValues i).val := by
  have invCoord : comparison.inv ≫ coord A 3 2 i = ↾fun x : Q ↦ (Pi.π F i x).val := by
    simp only [comparison, primePowerTupleIdealIso, fromIdeal, lift_coord]
  have h := ConcreteCategory.congr_hom invCoord (independent PUnit.unit)
  change coord A 3 2 i (comparison.inv (independent PUnit.unit)) =
    (Pi.π F i (independent PUnit.unit)).val at h
  rw [h]
  unfold independent
  rw [Types.pi_lift_π_apply]
  rfl

-- Independently supplied ideal elements reconstruct distinct native tuple coordinates.
example : coord A 3 2 0 (comparison.inv (independent PUnit.unit)) = 2 ∧
    coord A 3 2 1 (comparison.inv (independent PUnit.unit)) = 10 ∧
    coord A 3 2 0 (comparison.inv (independent PUnit.unit)) *
      coord A 3 2 1 (comparison.inv (independent PUnit.unit)) = 4 := by
  rw [readInverse, readInverse]
  decide

-- The length-three mixed word `(0,0,1)` excludes the native order-three point at order two.
example : direct PUnit.unit ∉ Set.range (orderInclusion A 2 (show 2 ≤ 3 by decide)) := by
  rintro ⟨z, hz⟩
  have hcoord (i : Fin 2) : coord A 2 2 i z = firstTuple i := by
    have h := ConcreteCategory.congr_hom (orderInclusion_coord A 2 (show 2 ≤ 3 by decide) i) z
    change coord A 3 2 i (orderInclusion A 2 (show 2 ≤ 3 by decide) z) = _ at h
    rw [hz] at h
    exact h.symm.trans (directCoord i)
  let w : Fin 3 → Fin 2 := ![0, 0, 1]
  have hw := prod_coord A 2 2 (𝟙 (D 2)) w
  simp only [Category.id_comp] at hw
  have hv : (∏ j, coord A 2 2 (w j) z) = (0 : A) := by
    rw [← productAt]
    exact ConcreteCategory.congr_hom hw z
  simp_rw [hcoord] at hv
  exact (by decide : (∏ j, firstTuple (w j)) ≠ 0) hv

example : ¬ IsIso (orderInclusion A 2 (show 2 ≤ 3 by decide)) := by
  rw [isIso_orderInclusion_primePower_iff (fun _ _ ↦ rfl) (fun _ ↦ rfl) Nat.prime_two (by decide)]
  decide

example : IsIso (orderInclusion A 0 (show 2 ≤ 3 by decide)) :=
  (isIso_orderInclusion_primePower_iff (fun _ _ ↦ rfl) (fun _ ↦ rfl) Nat.prime_two
    (by decide) 0 (show 2 ≤ 3 by decide)).mpr (Or.inl rfl)

private abbrev J₂ : Ideal A := Ideal.span { ((2 : ℕ) : A) ^ (4 ⌈/⌉ (2 + 1)) }
private abbrev F₂ (_ : Fin 2) := (J₂ : Type)
private abbrev comparison₂ : D 2 ≅ ∏ᶜ F₂ :=
  primePowerTupleIdealIso (fun _ _ ↦ rfl) (fun _ ↦ rfl) Nat.prime_two (by decide) 2 2

example : orderInclusion A 2 (show 2 ≤ 3 by decide) ≫ comparison.hom =
    comparison₂.hom ≫ Limits.Pi.map (f := F₂) (g := F)
      (fun _ ↦ ↾Submodule.inclusion (primePowerTupleIdeal_le 2 4 (show 2 ≤ 3 by decide))) :=
  primePowerTupleIdealIso_orderInclusion (fun _ _ ↦ rfl) (fun _ ↦ rfl) Nat.prime_two
    (by decide) 2 (show 2 ≤ 3 by decide)

private abbrev step : 2 ≤ 3 := by decide
private def lowerTuple : Fin 2 → A := ![4, 12]
private theorem lowerWords : ∀ w : Fin 3 → Fin 2, (∏ j, lowerTuple (w j)) = 0 := by decide

private def lower : PUnit ⟶ D 2 :=
  lift A 2 2 (fun i ↦ ↾fun _ ↦ lowerTuple i) (fun w ↦ ConcreteCategory.ext_apply fun t ↦ by
    rw [productAt]
    exact lowerWords w)

private abbrev tupleThenIdeal : D 2 ⟶ Q := orderInclusion A 2 step ≫ comparison.hom

private def includeIdeal (i : Fin 2) : F₂ i ⟶ F i :=
  ↾Submodule.inclusion (primePowerTupleIdeal_le 2 4 step)

private abbrev idealThenInclusion : D 2 ⟶ Q :=
  comparison₂.hom ≫ Limits.Pi.map includeIdeal

private theorem readTupleThenIdeal (i : Fin 2) :
    (Pi.π F i (tupleThenIdeal (lower PUnit.unit))).val = lowerTuple i := by
  let x := orderInclusion A 2 step (lower PUnit.unit)
  change (Pi.π F i (comparison.hom x)).val = _
  unfold comparison primePowerTupleIdealIso
  rw [Types.pi_lift_π_apply]
  change coord A 3 2 i x = _
  have h := ConcreteCategory.congr_hom (orderInclusion_coord A 2 step i) (lower PUnit.unit)
  exact h.trans (ConcreteCategory.congr_hom (lift_coord A 2 2 _ _ i) PUnit.unit)

private theorem readIdealThenInclusion (i : Fin 2) :
    (Pi.π F i (idealThenInclusion (lower PUnit.unit))).val = lowerTuple i := by
  let y := comparison₂.hom (lower PUnit.unit)
  change (Pi.π F i (Limits.Pi.map includeIdeal y)).val = _
  have h := ConcreteCategory.congr_hom (Limits.Pi.map_π includeIdeal i) y
  change Pi.π F i (Limits.Pi.map includeIdeal y) = includeIdeal i (Pi.π F₂ i y) at h
  rw [h]
  change (Pi.π F₂ i (comparison₂.hom (lower PUnit.unit))).val = _
  unfold comparison₂ primePowerTupleIdealIso
  rw [Types.pi_lift_π_apply]
  exact ConcreteCategory.congr_hom (lift_coord A 2 2 _ _ i) PUnit.unit

-- The lower tuple retains both residues along each actual order-inclusion path.
example : (Pi.π F 0 (tupleThenIdeal (lower PUnit.unit))).val = 4 ∧
    (Pi.π F 1 (tupleThenIdeal (lower PUnit.unit))).val = 12 :=
  ⟨(readTupleThenIdeal 0).trans (by decide), (readTupleThenIdeal 1).trans (by decide)⟩

example : (Pi.π F 0 (idealThenInclusion (lower PUnit.unit))).val = 4 ∧
    (Pi.π F 1 (idealThenInclusion (lower PUnit.unit))).val = 12 :=
  ⟨(readIdealThenInclusion 0).trans (by decide), (readIdealThenInclusion 1).trans (by decide)⟩

private def emptySource : PUnit ⟶ higherInfinitesimalsTuple A 2 0 :=
  lift A 2 0 (fun i ↦ i.elim0) (fun w ↦ (w 0).elim0)

private def emptyTarget : Bool ⟶ higherInfinitesimalsTuple A 3 0 :=
  lift A 3 0 (fun i ↦ i.elim0) (fun w ↦ (w 0).elim0)

-- Although the ideal thresholds are different, the target point has the empty source preimage.
example : orderInclusion A 0 step (emptySource PUnit.unit) = emptyTarget true := by
  let atTrue : PUnit ⟶ Bool := ↾fun _ ↦ true
  have h : emptySource ≫ orderInclusion A 0 step = atTrue ≫ emptyTarget :=
    higherInfinitesimalsTuple.hom_ext A 3 0 (fun i ↦ i.elim0)
  exact ConcreteCategory.congr_hom h PUnit.unit

end PrimePowerTupleOrderStrataTest
