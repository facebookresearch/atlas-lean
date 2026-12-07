/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleRingMap
public import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks

/-!
# Higher infinitesimal tuples of a wide pullback of rings

If a cone of commutative ring maps is limiting on carriers, its maps on higher
infinitesimal tuples give a limiting wide pullback cone. To lift a compatible
family, lift each coordinate in the given carrier cone. The existing word
equations then follow because the base and factor projections jointly detect
zero. The base projection is needed even when the family of factors is empty.
-/

public noncomputable section

namespace CategoryTheory.higherInfinitesimalsTuple

open Limits MonoidalCategory Opposite
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

universe u v w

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

local notation "L[" X "]" => higherInfinitesimalsTuple X k n

variable (h : IsLimit (WidePullbackCone.mk b.hom (fun i ↦ (p i).hom) hw))

private theorem compatCoord (s : WidePullbackCone (fun i ↦ map k n (f i)))
    (j : Fin n) (i : I) : (s.π i ≫ coord (R i).X k n j) ≫ (f i).hom =
      s.base ≫ coord A.X k n j := by
  rw [Category.assoc, ← map_coord k n (f i), ← Category.assoc, s.condition]

private def liftCoord (s : WidePullbackCone (fun i ↦ map k n (f i))) (j : Fin n) :
    s.pt ⟶ P.X :=
  WidePullbackCone.IsLimit.lift h (s.base ≫ coord A.X k n j)
    (fun i ↦ s.π i ≫ coord (R i).X k n j) (compatCoord k n f s j)

private theorem liftCoord_base (s : WidePullbackCone (fun i ↦ map k n (f i))) (j : Fin n) :
    liftCoord k n f b p hw h s j ≫ b.hom = s.base ≫ coord A.X k n j :=
  WidePullbackCone.IsLimit.lift_base h _ _ _

private theorem liftCoord_π (s : WidePullbackCone (fun i ↦ map k n (f i))) (j : Fin n) (i : I) :
    liftCoord k n f b p hw h s j ≫ (p i).hom = s.π i ≫ coord (R i).X k n j :=
  WidePullbackCone.IsLimit.lift_π h _ _ _ i

private theorem liftCoord_words (s : WidePullbackCone (fun i ↦ map k n (f i)))
    (word : Fin (k + 1) → Fin n) : ∏ j, liftCoord k n f b p hw h s (word j) = 0 := by
  let x (j : Fin (k + 1)) := liftCoord k n f b p hw h s (word j)
  apply WidePullbackCone.IsLimit.hom_ext h
  · let β : (s.pt ⟶ P.X) →+* (s.pt ⟶ A.X) :=
      ((yonedaCommRing.map b).app (op s.pt)).hom
    change β (∏ j, x j) = β 0
    rw [map_prod, map_zero]
    simpa only [x, show ∀ j, β (liftCoord k n f b p hw h s j) = s.base ≫ coord A.X k n j from
      fun j ↦ liftCoord_base k n f b p hw h s j] using prod_coord A.X k n s.base word
  · intro i
    let π : (s.pt ⟶ P.X) →+* (s.pt ⟶ (R i).X) :=
      ((yonedaCommRing.map (p i)).app (op s.pt)).hom
    change π (∏ j, x j) = π 0
    rw [map_prod, map_zero]
    simpa only [x, show ∀ j, π (liftCoord k n f b p hw h s j) = s.π i ≫ coord (R i).X k n j from
      fun j ↦ liftCoord_π k n f b p hw h s j i] using prod_coord (R i).X k n (s.π i) word

variable
  [HasProduct (fun _ : Fin n ↦ P.X)] [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ P.X)]
  [HasTupleEqualizer[P.X,k,n]]

/-- The induced wide pullback cone on the native higher tuple loci, with the base
and factor maps acting by the original ring morphisms. -/
def widePullbackRingCone : WidePullbackCone (fun i ↦ map k n (f i)) :=
  WidePullbackCone.mk (map k n b) (fun i ↦ map k n (p i)) (fun i ↦
    (map_comp k n (p i) (f i)).symm.trans
      (congrArg (map k n) (CommRingObjCat.hom_ext (hw i))))

private def liftTuple (s : WidePullbackCone (fun i ↦ map k n (f i))) : s.pt ⟶ L[P.X] :=
  lift P.X k n (liftCoord k n f b p hw h s) (liftCoord_words k n f b p hw h s)

/-- The actual tuple cone is limiting whenever the original ring cone is limiting on
carriers. The hypothesis is only the limit property of this particular cone. -/
def widePullbackRingIsLimit : IsLimit (widePullbackRingCone k n f b p hw) := by
  apply WidePullbackCone.IsLimit.mk _ (liftTuple k n f b p hw h)
  · intro s
    apply hom_ext A.X k n
    intro j
    change (liftTuple k n f b p hw h s ≫ map k n b) ≫ coord A.X k n j = _
    rw [Category.assoc, map_coord, ← Category.assoc, liftTuple, lift_coord]
    exact liftCoord_base k n f b p hw h s j
  · intro s i
    apply hom_ext (R i).X k n
    intro j
    change (liftTuple k n f b p hw h s ≫ map k n (p i)) ≫ coord (R i).X k n j = _
    rw [Category.assoc, map_coord, ← Category.assoc, liftTuple, lift_coord]
    exact liftCoord_π k n f b p hw h s j i
  · intro s m hb hp
    change s.pt ⟶ L[P.X] at m
    change m ≫ map k n b = s.base at hb
    change ∀ i, m ≫ map k n (p i) = s.π i at hp
    apply hom_ext P.X k n
    intro j
    rw [liftTuple, lift_coord]
    apply WidePullbackCone.IsLimit.hom_ext h
    · change (m ≫ coord P.X k n j) ≫ b.hom = liftCoord k n f b p hw h s j ≫ b.hom
      rw [liftCoord_base, Category.assoc, ← map_coord, ← Category.assoc]
      exact congrArg (· ≫ coord A.X k n j) hb
    · intro i
      change (m ≫ coord P.X k n j) ≫ (p i).hom = liftCoord k n f b p hw h s j ≫ (p i).hom
      rw [liftCoord_π, Category.assoc, ← map_coord, ← Category.assoc]
      exact congrArg (· ≫ coord (R i).X k n j) (hp i)

variable (s : WidePullbackCone (fun i ↦ map k n (f i))) (hs : IsLimit s)

/-- The native tuple locus over the carrier pullback is isomorphic to the chosen
wide pullback of the factor loci over the base locus. -/
def widePullbackRingIso : L[P.X] ≅ s.pt :=
  (widePullbackRingIsLimit k n f b p hw h).conePointUniqueUpToIso hs

/-- The forward comparison has the original base leg on higher tuples. -/
theorem widePullbackRingIso_hom_base :
    (widePullbackRingIso k n f b p hw h s hs).hom ≫ s.base = map k n b :=
  IsLimit.conePointUniqueUpToIso_hom_comp (widePullbackRingIsLimit k n f b p hw h) hs none

/-- The forward comparison has every original factor leg on higher tuples. -/
theorem widePullbackRingIso_hom_π (i : I) :
    (widePullbackRingIso k n f b p hw h s hs).hom ≫ s.π i = map k n (p i) :=
  IsLimit.conePointUniqueUpToIso_hom_comp (widePullbackRingIsLimit k n f b p hw h) hs (some i)

/-- The inverse comparison preserves the base leg. -/
theorem widePullbackRingIso_inv_base :
    (widePullbackRingIso k n f b p hw h s hs).inv ≫ map k n b = s.base :=
  IsLimit.conePointUniqueUpToIso_inv_comp (widePullbackRingIsLimit k n f b p hw h) hs none

/-- The inverse comparison preserves every factor leg. -/
theorem widePullbackRingIso_inv_π (i : I) :
    (widePullbackRingIso k n f b p hw h s hs).inv ≫ map k n (p i) = s.π i :=
  IsLimit.conePointUniqueUpToIso_inv_comp (widePullbackRingIsLimit k n f b p hw h) hs (some i)

end CategoryTheory.higherInfinitesimalsTuple
