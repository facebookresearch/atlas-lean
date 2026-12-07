/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleRingMap

/-!
# Higher infinitesimal tuples under a monic ring map

For a map of commutative ring objects with monic carrier morphism, the higher tuple
locus is the inverse image of the target locus in the source coordinate power. The
ring map sends each defining word to the word with the same labels, including repeats;
monicity reflects its vanishing.
-/

public noncomputable section

namespace CategoryTheory.higherInfinitesimalsTuple

open Limits MonoidalCategory Opposite
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

universe u v

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (k n : ℕ) {R S : CommRingObjCat C}
  [HasProduct (fun _ : Fin n ↦ R.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R.X)] [HasTupleEqualizer[R.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ S.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ S.X)] [HasTupleEqualizer[S.X,k,n]]

local notation "ι[" A "]" =>
  (polynomialLocus.ι (CommRingObjCat.X A) (Int.castRingHom (𝟙_ C ⟶ CommRingObjCat.X A))
    (higherInfinitesimalEquations k n) :
      higherInfinitesimalsTuple (CommRingObjCat.X A) k n ⟶
        ∏ᶜ fun _ : Fin n ↦ CommRingObjCat.X A)

/-- For a ring-object map whose carrier map is monic, the natural square of tuple inclusions
into the coordinate powers is a pullback. No pullback needs to be chosen in advance. -/
theorem isPullback_map_of_mono (f : R ⟶ S) [Mono f.hom] :
    IsPullback (map k n f) (ι[R]) (ι[S]) (Limits.Pi.map fun _ : Fin n ↦ f.hom) := by
  have comm : map k n f ≫ ι[S] = ι[R] ≫ Limits.Pi.map (fun _ : Fin n ↦ f.hom) := by
    apply Pi.hom_ext
    intro i
    have mapAt : map k n f ≫ (ι[S] ≫ Limits.Pi.π _ i) =
        (ι[R] ≫ Limits.Pi.π _ i) ≫ f.hom := by
      change map k n f ≫ coord S.X k n i = coord R.X k n i ≫ f.hom
      exact map_coord k n f i
    have powerAt := Limits.Pi.map_π (fun _ : Fin n ↦ f.hom) i
    exact (Category.assoc (map k n f) (ι[S]) (Limits.Pi.π _ i)).trans (mapAt.trans
      ((Category.assoc (ι[R]) (Limits.Pi.π _ i) f.hom).trans
        ((congrArg (fun q ↦ ι[R] ≫ q) powerAt.symm).trans
          (Category.assoc (ι[R]) (Limits.Pi.map fun _ : Fin n ↦ f.hom)
            (Limits.Pi.π _ i)).symm)))
  let x (s : PullbackCone (ι[S]) (Limits.Pi.map fun _ : Fin n ↦ f.hom)) (i : Fin n) :=
    s.snd ≫ Pi.π (fun _ : Fin n ↦ R.X) i
  have hx (s : PullbackCone (ι[S]) (Limits.Pi.map fun _ : Fin n ↦ f.hom)) (i : Fin n) :
      x s i ≫ f.hom = s.fst ≫ coord S.X k n i := by
    have h := congrArg (fun g ↦ g ≫ Pi.π (fun _ : Fin n ↦ S.X) i) s.condition.symm
    change x s i ≫ f.hom = s.fst ≫ ι[S] ≫ Pi.π (fun _ : Fin n ↦ S.X) i
    simpa only [x, Category.assoc, Limits.Pi.map_π] using h
  have words (s : PullbackCone (ι[S]) (Limits.Pi.map fun _ : Fin n ↦ f.hom))
      (a : Fin (k + 1) → Fin n) : (∏ j, x s (a j)) = 0 := by
    let φ : (s.pt ⟶ R.X) →+* (s.pt ⟶ S.X) := ((yonedaCommRing.map f).app (op s.pt)).hom
    apply (cancel_mono f.hom).mp
    change φ (∏ j, x s (a j)) = φ 0
    rw [map_prod, map_zero]
    exact (Finset.prod_congr rfl fun j _ ↦ hx s (a j)).trans (prod_coord S.X k n s.fst a)
  let fill (s : PullbackCone (ι[S]) (Limits.Pi.map fun _ : Fin n ↦ f.hom)) :=
    lift R.X k n (x s) (words s)
  have hfill (s : PullbackCone (ι[S]) (Limits.Pi.map fun _ : Fin n ↦ f.hom)) (i : Fin n) :
      fill s ≫ coord R.X k n i = x s i := lift_coord R.X k n _ _ i
  refine IsPullback.of_isLimit' ⟨comm⟩ (PullbackCone.IsLimit.mk comm fill ?_ ?_ ?_)
  · intro s
    apply hom_ext S.X k n
    intro i
    rw [Category.assoc, map_coord, ← Category.assoc]
    exact (congrArg (fun q ↦ q ≫ f.hom) (hfill s i)).trans (hx s i)
  · intro s
    apply Pi.hom_ext
    intro i
    have atVertex : fill s ≫ (ι[R] ≫ Pi.π _ i) = s.snd ≫ Pi.π _ i := by
      change fill s ≫ coord R.X k n i = x s i
      exact hfill s i
    exact (Category.assoc (fill s) (ι[R]) (Pi.π _ i)).trans atVertex
  · intro s g _ hg
    apply hom_ext R.X k n
    intro i
    exact ((Category.assoc g (ι[R]) (Pi.π _ i)).symm.trans
      (congrArg (fun q ↦ q ≫ Pi.π _ i) hg)).trans (hfill s i).symm

end CategoryTheory.higherInfinitesimalsTuple
