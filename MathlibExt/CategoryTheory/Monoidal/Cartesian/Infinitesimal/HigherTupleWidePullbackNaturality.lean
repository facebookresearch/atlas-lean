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
# Naturality of the wide pullback comparison for higher tuples

The native wide pullback lift of a commuting family of ring maps preserves the ring
operations, as detected by the base and factor legs. The same lift on tuple loci
commutes with the native comparison.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)
open scoped AddMonObj MonObj CommRingObj RingObj

namespace CategoryTheory.higherInfinitesimalsTuple

universe u v w

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {J : Type w} {P Q A B : CommRingObjCat C} {R S : J → CommRingObjCat C}
  {f : ∀ j, R j ⟶ A} {g : ∀ j, S j ⟶ B}
  (b : P ⟶ A) (p : ∀ j, P ⟶ R j) (w : ∀ j, (p j).hom ≫ (f j).hom = b.hom)
  (c : Q ⟶ B) (q : ∀ j, Q ⟶ S j) (z : ∀ j, (q j).hom ≫ (g j).hom = c.hom)
  (hq : IsLimit (WidePullbackCone.mk c.hom (fun j ↦ (q j).hom) z))
  (a : A ⟶ B) (r : ∀ j, R j ⟶ S j) (h : ∀ j, f j ≫ a = r j ≫ g j)

include w h in
private theorem carrier_condition (j : J) :
    ((p j).hom ≫ (r j).hom) ≫ (g j).hom = b.hom ≫ a.hom := calc
  _ = (p j).hom ≫ ((f j).hom ≫ a.hom) := by
    rw [Category.assoc, ← show (f j).hom ≫ a.hom = (r j).hom ≫ (g j).hom from
      congrArg CommRingObjCat.Hom.hom (h j)]
  _ = _ := by rw [← Category.assoc, w j]

include w h in
/-- The native lift to the supplied target carrier cone is a ring morphism. The base
leg is used to detect the ring equations even when there are no factor legs. -/
def widePullbackCarrierRingMap : P ⟶ Q where
  hom := WidePullbackCone.IsLimit.lift hq (b.hom ≫ a.hom)
    (fun j ↦ (p j).hom ≫ (r j).hom) (carrier_condition b p w a r h)
  isRingHom := by
    let m : P.X ⟶ Q.X := WidePullbackCone.IsLimit.lift hq (b.hom ≫ a.hom)
      (fun j ↦ (p j).hom ≫ (r j).hom) (carrier_condition b p w a r h)
    have hb : m ≫ c.hom = b.hom ≫ a.hom := WidePullbackCone.IsLimit.lift_base hq _ _ _
    have hp (j : J) : m ≫ (q j).hom = (p j).hom ≫ (r j).hom :=
      WidePullbackCone.IsLimit.lift_π hq _ _ _ j
    let : IsRingHom (m ≫ c.hom) := hb.symm ▸ (by infer_instance : IsRingHom (b.hom ≫ a.hom))
    let (j : J) : IsRingHom (m ≫ (q j).hom) :=
      (hp j).symm ▸ (by infer_instance : IsRingHom ((p j).hom ≫ (r j).hom))
    have zero_after {E : C} [CommRingObj E] (e : Q.X ⟶ E) [IsRingHom e]
        [IsRingHom (m ≫ e)] : (ζ ≫ m) ≫ e = ζ ≫ e := by
      rw [Category.assoc, IsAddMonHom.zero_hom (m ≫ e), IsAddMonHom.zero_hom e]
    have one_after {E : C} [CommRingObj E] (e : Q.X ⟶ E) [IsRingHom e]
        [IsRingHom (m ≫ e)] : (η ≫ m) ≫ e = η ≫ e := by
      rw [Category.assoc, IsMonHom.one_hom (m ≫ e), IsMonHom.one_hom e]
    have add_after {E : C} [CommRingObj E] (e : Q.X ⟶ E) [IsRingHom e]
        [IsRingHom (m ≫ e)] : (σ ≫ m) ≫ e = ((m ⊗ₘ m) ≫ σ) ≫ e := by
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

/-- The induced carrier ring map has the given base composite. -/
@[reassoc]
theorem widePullbackCarrierRingMap_base :
    widePullbackCarrierRingMap b p w c q z hq a r h ≫ c = b ≫ a :=
  CommRingObjCat.hom_ext (WidePullbackCone.IsLimit.lift_base hq _ _ _)

/-- The induced carrier ring map has the given composite with each factor projection. -/
@[reassoc]
theorem widePullbackCarrierRingMap_π (j : J) :
    widePullbackCarrierRingMap b p w c q z hq a r h ≫ q j = p j ≫ r j :=
  CommRingObjCat.hom_ext (WidePullbackCone.IsLimit.lift_π hq _ _ _ j)

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable (k n : ℕ)
  [HasProduct (fun _ : Fin n ↦ A.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ A.X)]
  [HasTupleEqualizer[A.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ B.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ B.X)]
  [HasTupleEqualizer[B.X,k,n]]
  [∀ j, HasProduct (fun _ : Fin n ↦ (R j).X)]
  [∀ j, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (R j).X)]
  [∀ j, HasTupleEqualizer[(R j).X,k,n]]
  [∀ j, HasProduct (fun _ : Fin n ↦ (S j).X)]
  [∀ j, HasProduct (fun _ : Fin (k + 1) → Fin n ↦ (S j).X)]
  [∀ j, HasTupleEqualizer[(S j).X,k,n]]
  [HasProduct (fun _ : Fin n ↦ P.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ P.X)]
  [HasTupleEqualizer[P.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ Q.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ Q.X)]
  [HasTupleEqualizer[Q.X,k,n]]

/-- The induced carrier ring map on higher tuples corresponds under the given comparisons
to the native wide pullback lift of the base and factor tuple maps. -/
theorem widePullbackRingIso_naturality
    (hp : IsLimit (WidePullbackCone.mk b.hom (fun j ↦ (p j).hom) w))
    (s : WidePullbackCone (fun j ↦ map k n (f j))) (hs : IsLimit s)
    (t : WidePullbackCone (fun j ↦ map k n (g j))) (ht : IsLimit t) :
    map k n (widePullbackCarrierRingMap b p w c q z hq a r h) ≫
        (widePullbackRingIso k n g c q z hq t ht).hom =
      (widePullbackRingIso k n f b p w hp s hs).hom ≫
        WidePullbackCone.IsLimit.lift ht (s.base ≫ map k n a)
          (fun j ↦ s.π j ≫ map k n (r j)) (fun j ↦ by
            rw [Category.assoc, ← map_comp, ← h j, map_comp, ← Category.assoc, s.condition]) := by
  apply WidePullbackCone.IsLimit.hom_ext ht
  · simp only [Category.assoc, widePullbackRingIso_hom_base, WidePullbackCone.IsLimit.lift_base]
    rw [← Category.assoc, widePullbackRingIso_hom_base, ← map_comp, ← map_comp,
      widePullbackCarrierRingMap_base]
  · intro j
    simp only [Category.assoc, widePullbackRingIso_hom_π, WidePullbackCone.IsLimit.lift_π]
    rw [← Category.assoc, widePullbackRingIso_hom_π, ← map_comp, ← map_comp,
      widePullbackCarrierRingMap_π]

end CategoryTheory.higherInfinitesimalsTuple
