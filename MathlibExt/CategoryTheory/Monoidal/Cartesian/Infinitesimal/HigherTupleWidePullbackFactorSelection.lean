/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import
  MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleWidePullbackRing

/-!
# Factor selection in wide pullbacks of higher infinitesimal tuples

A function from target factor labels to source factor labels induces a map of wide
pullbacks over the same base, with repetitions and omissions allowed. The comparison
of ring and tuple pullbacks respects this map, including the empty target, which still
retains the base leg.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped AddMonObj MonObj CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u v w w'

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {I : Type w} {J : Type w'} {P Q A : CommRingObjCat C} {R : I → CommRingObjCat C}
  (f : ∀ i, R i ⟶ A) (choose : J → I)
  (b : P ⟶ A) (p : ∀ i, P ⟶ R i) (hw : ∀ i, (p i).hom ≫ (f i).hom = b.hom)
  (c : Q ⟶ A) (q : ∀ j, Q ⟶ R (choose j)) (hz : ∀ j, (q j).hom ≫ (f (choose j)).hom = c.hom)
  (hq : IsLimit (WidePullbackCone.mk c.hom (fun j ↦ (q j).hom) hz))

include hw in
/-- The map of ring pullbacks is the native carrier lift of the unchanged base leg and the
selected factor legs. The base and target factor projections detect each ring equation. -/
@[expose]
def widePullbackFactorRingMap : P ⟶ Q where
  hom := WidePullbackCone.IsLimit.lift hq b.hom (fun j ↦ (p (choose j)).hom) (fun j ↦ hw (choose j))
  isRingHom := by
    let m : P.X ⟶ Q.X := WidePullbackCone.IsLimit.lift hq b.hom
      (fun j ↦ (p (choose j)).hom) (fun j ↦ hw (choose j))
    have hb : m ≫ c.hom = b.hom := WidePullbackCone.IsLimit.lift_base hq _ _ _
    have hp (j : J) : m ≫ (q j).hom = (p (choose j)).hom :=
      WidePullbackCone.IsLimit.lift_π hq _ _ _ j
    let : IsRingHom (m ≫ c.hom) := hb.symm ▸ (by infer_instance : IsRingHom b.hom)
    let (j : J) : IsRingHom (m ≫ (q j).hom) :=
      (hp j).symm ▸ (by infer_instance : IsRingHom (p (choose j)).hom)
    have zero_after {E : C} [CommRingObj E] (e : Q.X ⟶ E) [IsRingHom e]
        [IsRingHom (m ≫ e)] : (ζ ≫ m) ≫ e = ζ ≫ e := by
      rw [Category.assoc, IsAddMonHom.zero_hom (m ≫ e), IsAddMonHom.zero_hom e]
    have one_after {E : C} [CommRingObj E] (e : Q.X ⟶ E) [IsRingHom e]
        [IsRingHom (m ≫ e)] : (η ≫ m) ≫ e = η ≫ e := by
      rw [Category.assoc, IsMonHom.one_hom (m ≫ e), IsMonHom.one_hom e]
    have add_after {E : C} [CommRingObj E] (e : Q.X ⟶ E) [IsRingHom e]
        [IsRingHom (m ≫ e)] : (AddMonObj.add ≫ m) ≫ e = ((m ⊗ₘ m) ≫ AddMonObj.add) ≫ e := by
      simp only [Category.assoc]
      rw [IsAddMonHom.add_hom (m ≫ e), IsAddMonHom.add_hom e, ← Category.assoc,
        tensorHom_comp_tensorHom]
    have mul_after {E : C} [CommRingObj E] (e : Q.X ⟶ E) [IsRingHom e]
        [IsRingHom (m ≫ e)] : (μ ≫ m) ≫ e = ((m ⊗ₘ m) ≫ μ) ≫ e := by
      simp only [Category.assoc]
      rw [IsMonHom.mul_hom (m ≫ e), IsMonHom.mul_hom e, ← Category.assoc,
        tensorHom_comp_tensorHom]
    exact
      { zero_hom := WidePullbackCone.IsLimit.hom_ext hq (zero_after c.hom)
          (fun j ↦ zero_after (q j).hom)
        one_hom := WidePullbackCone.IsLimit.hom_ext hq (one_after c.hom)
          (fun j ↦ one_after (q j).hom)
        add_hom := WidePullbackCone.IsLimit.hom_ext hq (add_after c.hom)
          (fun j ↦ add_after (q j).hom)
        mul_hom := WidePullbackCone.IsLimit.hom_ext hq (mul_after c.hom)
          (fun j ↦ mul_after (q j).hom) }

/-- Factor selection fixes the base projection of the ring pullback. -/
@[reassoc]
theorem widePullbackFactorRingMap_base :
    widePullbackFactorRingMap f choose b p hw c q hz hq ≫ c = b :=
  CommRingObjCat.hom_ext (WidePullbackCone.IsLimit.lift_base hq _ _ _)

/-- The projection to a target factor is the source projection at its selected label. -/
@[reassoc]
theorem widePullbackFactorRingMap_π (j : J) :
    widePullbackFactorRingMap f choose b p hw c q hz hq ≫ q j = p (choose j) :=
  CommRingObjCat.hom_ext (WidePullbackCone.IsLimit.lift_π hq _ _ _ j)

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable (k n : ℕ)
  [HasProduct (fun _ : Fin n ↦ A.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ A.X)]
  [HasTupleEqualizer[A.X,k,n]]
  [∀ i, HasProduct (fun _ : Fin n ↦ (R i).X)]
  [∀ i, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (R i).X)]
  [∀ i, HasTupleEqualizer[(R i).X,k,n]]

/-- The map of wide tuple cones is the native lift of the base and selected tuple projections. -/
@[expose]
def widePullbackTupleFactorMap (s : WidePullbackCone (fun i ↦ map k n (f i)))
    (t : WidePullbackCone (fun j ↦ map k n (f (choose j)))) (ht : IsLimit t) : s.pt ⟶ t.pt :=
  WidePullbackCone.IsLimit.lift ht s.base (fun j ↦ s.π (choose j)) (fun j ↦ s.condition (choose j))

/-- The tuple-cone map preserves the original base tuple, also when there are no target factors. -/
@[reassoc]
theorem widePullbackTupleFactorMap_base (s : WidePullbackCone (fun i ↦ map k n (f i)))
    (t : WidePullbackCone (fun j ↦ map k n (f (choose j)))) (ht : IsLimit t) :
    widePullbackTupleFactorMap f choose k n s t ht ≫ t.base = s.base :=
  WidePullbackCone.IsLimit.lift_base ht _ _ _

/-- Each target tuple factor is read from the selected source tuple factor. -/
@[reassoc]
theorem widePullbackTupleFactorMap_π (s : WidePullbackCone (fun i ↦ map k n (f i)))
    (t : WidePullbackCone (fun j ↦ map k n (f (choose j)))) (ht : IsLimit t) (j : J) :
    widePullbackTupleFactorMap f choose k n s t ht ≫ t.π j = s.π (choose j) :=
  WidePullbackCone.IsLimit.lift_π ht _ _ _ j

variable
  [HasProduct (fun _ : Fin n ↦ P.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ P.X)]
  [HasTupleEqualizer[P.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ Q.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ Q.X)]
  [HasTupleEqualizer[Q.X,k,n]]

/-- Applying the tuple functor to a ring factor-selection lift agrees, under the native wide
pullback comparisons, with the tuple factor-selection lift for the same function of labels. -/
theorem widePullbackRingIso_factorSelection
    (hp : IsLimit (WidePullbackCone.mk b.hom (fun i ↦ (p i).hom) hw))
    (s : WidePullbackCone (fun i ↦ map k n (f i))) (hs : IsLimit s)
    (t : WidePullbackCone (fun j ↦ map k n (f (choose j)))) (ht : IsLimit t) :
    map k n (widePullbackFactorRingMap f choose b p hw c q hz hq) ≫
        (widePullbackRingIso k n (fun j ↦ f (choose j)) c q hz hq t ht).hom =
      (widePullbackRingIso k n f b p hw hp s hs).hom ≫
        widePullbackTupleFactorMap f choose k n s t ht := by
  apply WidePullbackCone.IsLimit.hom_ext ht
  · simp only [Category.assoc, widePullbackRingIso_hom_base, widePullbackTupleFactorMap_base,
      ← map_comp, widePullbackFactorRingMap_base]
  · intro j
    simp only [Category.assoc, widePullbackRingIso_hom_π, widePullbackTupleFactorMap_π,
      ← map_comp, widePullbackFactorRingMap_π]

end CategoryTheory.higherInfinitesimalsTuple
