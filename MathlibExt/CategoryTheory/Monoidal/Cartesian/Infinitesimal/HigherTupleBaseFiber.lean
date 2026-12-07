/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackRing

/-!
# Base fibers of higher tuples over a wide pullback of rings

At a fixed generalized base tuple, a tuple over the carrier wide pullback is
specified by a lift in each factor. The inverse keeps the entire chosen family,
not merely its existence. For an empty family the product has just one element.
-/

public noncomputable section

namespace CategoryTheory.higherInfinitesimalsTuple

open Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

universe u v w

private def baseFiberEquivOfCone {C : Type u} [Category.{v} C] {I : Type w}
    {P A T : C} {R : I → C} {f : ∀ i, R i ⟶ A}
    (s : WidePullbackCone f) (hs : IsLimit s) (e : P ≅ s.pt)
    (b : P ⟶ A) (p : ∀ i, P ⟶ R i) (wb : e.hom ≫ s.base = b)
    (wp : ∀ i, e.hom ≫ s.π i = p i) (a : T ⟶ A) :
    {z : T ⟶ P // z ≫ b = a} ≃ (∀ i, {x : T ⟶ R i // x ≫ f i = a}) := by
  have inv_base : e.inv ≫ b = s.base := by rw [← wb, Iso.inv_hom_id_assoc]
  have inv_factor (i : I) : e.inv ≫ p i = s.π i := by rw [← wp i, Iso.inv_hom_id_assoc]
  let forward (z : {z : T ⟶ P // z ≫ b = a}) (i : I) :
      {x : T ⟶ R i // x ≫ f i = a} :=
    ⟨z.val ≫ p i, by
      rw [← wp i]
      simp only [Category.assoc, s.condition]
      rw [wb]
      exact z.property⟩
  let assemble (x : ∀ i, {x : T ⟶ R i // x ≫ f i = a}) : T ⟶ s.pt :=
    WidePullbackCone.IsLimit.lift hs a (fun i ↦ (x i).val) (fun i ↦ (x i).property)
  have assemble_base (x : ∀ i, {x : T ⟶ R i // x ≫ f i = a}) : assemble x ≫ s.base = a :=
    WidePullbackCone.IsLimit.lift_base hs a (fun i ↦ (x i).val) (fun i ↦ (x i).property)
  have assemble_factor (x : ∀ i, {x : T ⟶ R i // x ≫ f i = a}) (i : I) :
      assemble x ≫ s.π i = (x i).val :=
    WidePullbackCone.IsLimit.lift_π hs a (fun j ↦ (x j).val) (fun j ↦ (x j).property) i
  let backward (x : ∀ i, {x : T ⟶ R i // x ≫ f i = a}) : {z : T ⟶ P // z ≫ b = a} :=
    ⟨assemble x ≫ e.inv, by rw [Category.assoc, inv_base, assemble_base]⟩
  refine { toFun := forward, invFun := backward, left_inv := ?_, right_inv := ?_ }
  · intro z
    apply Subtype.ext
    change assemble (forward z) ≫ e.inv = z.val
    apply (cancel_mono e.hom).1
    rw [Category.assoc, e.inv_hom_id, Category.comp_id]
    apply WidePullbackCone.IsLimit.hom_ext hs
    · rw [assemble_base, Category.assoc, wb, z.property]
    · intro i
      rw [assemble_factor, Category.assoc, wp]
  · intro x
    funext i
    apply Subtype.ext
    change (assemble x ≫ e.inv) ≫ p i = (x i).val
    rw [Category.assoc, inv_factor, assemble_factor]

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} (k n : ℕ) {P A : CommRingObjCat C} {R : I → CommRingObjCat C}
  (f : ∀ i, R i ⟶ A) (b : P ⟶ A) (p : ∀ i, P ⟶ R i)
  (hw : ∀ i, (p i).hom ≫ (f i).hom = b.hom)
  [HasProduct (fun _ : Fin n ↦ A.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ A.X)]
  [HasTupleEqualizer[A.X,k,n]]
  [∀ i, HasProduct (fun _ : Fin n ↦ (R i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (R i).X)]
  [∀ i, HasTupleEqualizer[(R i).X,k,n]]
  [HasProduct (fun _ : Fin n ↦ P.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ P.X)]
  [HasTupleEqualizer[P.X,k,n]]

local notation "L[" X "]" => higherInfinitesimalsTuple X k n

variable (h : IsLimit (WidePullbackCone.mk b.hom (fun i ↦ (p i).hom) hw))
  (s : WidePullbackCone (fun i ↦ map k n (f i))) (hs : IsLimit s)
  {T : C}

/-- The fiber at `a` of the native base leg is equivalent to the family of fibers
of the factor tuple maps at `a`. The forward map uses the original factor legs;
the inverse lifts the given family through the chosen tuple cone and compares back. -/
def widePullbackRingBaseFiberEquiv (a : T ⟶ higherInfinitesimalsTuple A.X k n) :
    {z : T ⟶ L[P.X] // z ≫ map k n b = a} ≃
      (∀ i, {x : T ⟶ L[(R i).X] // x ≫ map k n (f i) = a}) := by
  let F : ∀ i : I, L[(R i).X] ⟶ L[A.X] := fun i ↦ map k n (f i)
  let s' : WidePullbackCone F := s
  have hlim : IsLimit s' := hs
  let e : L[P.X] ≅ s'.pt := widePullbackRingIso k n f b p hw h s hs
  let β : L[P.X] ⟶ L[A.X] := map k n b
  let π (i : I) : L[P.X] ⟶ L[(R i).X] := map k n (p i)
  have hb : e.hom ≫ s'.base = β := widePullbackRingIso_hom_base k n f b p hw h s hs
  have hp : ∀ i, e.hom ≫ s'.π i = π i := widePullbackRingIso_hom_π k n f b p hw h s hs
  exact baseFiberEquivOfCone s' hlim e β π hb hp a

/-- The forward equivalence reads each factor by its original tuple map. -/
theorem widePullbackRingBaseFiberEquiv_apply (a : T ⟶ higherInfinitesimalsTuple A.X k n)
    (z : {z : T ⟶ L[P.X] // z ≫ map k n b = a}) (i : I) :
    (widePullbackRingBaseFiberEquiv k n f b p hw h s hs a z i).val = z.val ≫ map k n (p i) := by
  unfold widePullbackRingBaseFiberEquiv baseFiberEquivOfCone
  rfl

/-- The inverse is the native lift of the supplied family followed by the inverse
comparison from the chosen wide pullback to the native tuple locus. -/
theorem widePullbackRingBaseFiberEquiv_symm_val (a : T ⟶ higherInfinitesimalsTuple A.X k n)
    (x : ∀ i, {x : T ⟶ L[(R i).X] // x ≫ map k n (f i) = a}) :
    ((widePullbackRingBaseFiberEquiv k n f b p hw h s hs a).symm x).val =
      WidePullbackCone.IsLimit.lift hs a (fun i ↦ (x i).val) (fun i ↦ (x i).property) ≫
        (widePullbackRingIso k n f b p hw h s hs).inv := by
  unfold widePullbackRingBaseFiberEquiv baseFiberEquivOfCone
  rfl

end CategoryTheory.higherInfinitesimalsTuple
