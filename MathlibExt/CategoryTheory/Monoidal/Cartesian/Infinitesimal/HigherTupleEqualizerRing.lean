/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleRingMap

/-!
# Higher infinitesimal tuples of equalizer rings

If a ring morphism exhibits its carrier as an equalizer of two parallel ring morphisms,
the induced map on higher infinitesimal tuple loci exhibits the same equalizer. A compatible
tuple lifts one coordinate at a time through the carrier equalizer; monicity of its inclusion
reflects the vanishing of every word of the defining degree, including words with repeated
indices.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.higherInfinitesimalsTuple

open Category Limits MonoidalCategory Opposite
open CartesianMonoidalCategory (toUnit)
open scoped CommRingObj RingObj

universe v u

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (k n : ℕ) {P R S : CommRingObjCat C} {f g : R ⟶ S} {e : P ⟶ R}
  (w : e.hom ≫ f.hom = e.hom ≫ g.hom) (h : IsLimit (Fork.ofι e.hom w))

include h in
/-- A degree-`k+1` word in a generalized tuple on the carrier equalizer vanishes if and only
if it vanishes after applying the carrier equalizer inclusion. -/
theorem equalizerRing_monomial_eq_zero_iff {T : C} (x : Fin n → (T ⟶ P.X))
    (word : Fin (k + 1) → Fin n) :
    (∏ j, x (word j)) = 0 ↔ (∏ j, x (word j) ≫ e.hom) = 0 := by
  let φ : (T ⟶ P.X) →+* (T ⟶ R.X) := ((yonedaCommRing.map e).app (op T)).hom
  have hm : φ (∏ j, x (word j)) = ∏ j, x (word j) ≫ e.hom := map_prod φ _ _
  rw [← hm, ← φ.map_zero]
  have : Mono e.hom := Fork.IsLimit.mono h
  exact ⟨congrArg φ, fun eq ↦ (cancel_mono e.hom).1 eq⟩

variable [HasProduct (fun _ : Fin n ↦ R.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R.X)] [HasTupleEqualizer[R.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ S.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ S.X)] [HasTupleEqualizer[S.X,k,n]]

local notation "L[" X "]" => higherInfinitesimalsTuple X k n

private def liftedCoordinate (s : Fork (map k n f) (map k n g)) (i : Fin n) : s.pt ⟶ P.X :=
  Fork.IsLimit.lift h (s.ι ≫ coord R.X k n i) (by
    simpa only [Category.assoc, map_coord] using
      congrArg (fun a : s.pt ⟶ L[S.X] ↦ a ≫ coord S.X k n i) s.condition)

private theorem liftedCoordinate_comp (s : Fork (map k n f) (map k n g)) (i : Fin n) :
    liftedCoordinate k n w h s i ≫ e.hom = s.ι ≫ coord R.X k n i :=
  Fork.IsLimit.lift_ι' h _ _

private theorem liftedCoordinate_equations (s : Fork (map k n f) (map k n g))
    (word : Fin (k + 1) → Fin n) : (∏ j, liftedCoordinate k n w h s (word j)) = 0 := by
  apply (equalizerRing_monomial_eq_zero_iff k n w h _ word).2
  simpa only [liftedCoordinate_comp] using prod_coord R.X k n s.ι word

variable [HasProduct (fun _ : Fin n ↦ P.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ P.X)] [HasTupleEqualizer[P.X,k,n]]

/-- The induced map on the tuple loci equalizes the maps induced by the parallel ring maps
when the carrier inclusion equalizes the original pair. -/
abbrev ringEqualizerFork : Fork (map k n f) (map k n g) :=
  Fork.ofι (map k n e) ((map_comp k n e f).symm.trans
    ((congrArg (map k n) (CommRingObjCat.hom_ext w)).trans (map_comp k n e g)))

/-- If the carrier fork is limiting, the induced fork of higher tuple loci is limiting.
Its lift forms the carrier equalizer lift of every compatible coordinate, then lifts that
solution tuple through the tuple equalizer. -/
@[no_expose]
def ringEqualizerForkIsLimit : IsLimit (ringEqualizerFork k n w) := by
  refine Fork.IsLimit.mk _
    (fun s ↦ lift P.X k n (liftedCoordinate k n w h s) (liftedCoordinate_equations k n w h s))
    ?_ ?_
  · intro s
    apply hom_ext R.X k n
    intro i
    change (_ ≫ map k n e) ≫ coord R.X k n i = _
    simp only [Category.assoc, map_coord, lift_coord_assoc, liftedCoordinate_comp]
  · intro s m hm
    apply hom_ext P.X k n
    intro i
    have : Mono e.hom := Fork.IsLimit.mono h
    apply (cancel_mono e.hom).1
    change m ≫ map k n e = s.ι at hm
    change (m ≫ coord P.X k n i) ≫ e.hom = (_ ≫ coord P.X k n i) ≫ e.hom
    simpa only [Category.assoc, map_coord, lift_coord_assoc, liftedCoordinate_comp] using
      congrArg (fun a : s.pt ⟶ L[R.X] ↦ a ≫ coord R.X k n i) hm

variable [HasEqualizer (map k n f) (map k n g)]

/-- The higher tuple locus of the carrier equalizer is isomorphic to the chosen equalizer of
the two induced maps. Its inverse is the lift of the chosen equalizer fork into the limiting
fork of tuple loci. -/
def equalizerRingIso : L[P.X] ≅ equalizer (map k n f) (map k n g) :=
  (ringEqualizerForkIsLimit k n w h).conePointUniqueUpToIso (limit.isLimit _)

/-- The forward comparison followed by the chosen equalizer leg is the induced map of the
carrier inclusion. -/
@[reassoc (attr := simp)]
theorem equalizerRingIso_hom_ι :
    (equalizerRingIso k n w h).hom ≫ equalizer.ι (map k n f) (map k n g) = map k n e :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero

/-- The inverse comparison followed by the induced map of the carrier inclusion recovers the
chosen equalizer leg. -/
@[reassoc (attr := simp)]
theorem equalizerRingIso_inv_map :
    (equalizerRingIso k n w h).inv ≫ map k n e = equalizer.ι (map k n f) (map k n g) :=
  IsLimit.conePointUniqueUpToIso_inv_comp _ _ WalkingParallelPair.zero

end CategoryTheory.higherInfinitesimalsTuple
