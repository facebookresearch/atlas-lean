/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleRingMap

/-!
# Higher infinitesimal tuples of pullback rings

A square of commutative ring objects that is a pullback on the underlying objects is also a
pullback on higher tuple loci. Compatible tuples are paired coordinate by coordinate; their
word equations follow because both carrier projections detect zero jointly.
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
  (k n : ℕ) {P R S A : CommRingObjCat C}
  {f : R ⟶ A} {g : S ⟶ A} {p : P ⟶ R} {q : P ⟶ S}
  (h : IsPullback p.hom q.hom f.hom g.hom)

include h in
/-- On the carrier of a pullback of commutative ring objects, a word in a generalized tuple
vanishes if and only if the corresponding word vanishes under each carrier projection. -/
theorem pullbackRing_monomial_eq_zero_iff {T : C} (x : Fin n → (T ⟶ P.X))
    (word : Fin (k + 1) → Fin n) :
    (∏ j, x (word j)) = 0 ↔
      (∏ j, x (word j) ≫ p.hom) = 0 ∧ (∏ j, x (word j) ≫ q.hom) = 0 := by
  let left : (T ⟶ P.X) →+* (T ⟶ R.X) := ((yonedaCommRing.map p).app (op T)).hom
  let right : (T ⟶ P.X) →+* (T ⟶ S.X) := ((yonedaCommRing.map q).app (op T)).hom
  have lp : left (∏ j, x (word j)) = ∏ j, x (word j) ≫ p.hom := map_prod left _ _
  have rp : right (∏ j, x (word j)) = ∏ j, x (word j) ≫ q.hom := map_prod right _ _
  rw [← lp, ← rp, ← left.map_zero, ← right.map_zero]
  exact ⟨fun eq ↦ ⟨congrArg left eq, congrArg right eq⟩, fun ⟨hl, hr⟩ ↦ h.hom_ext hl hr⟩

variable [HasProduct (fun _ : Fin n ↦ R.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R.X)] [HasTupleEqualizer[R.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ S.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ S.X)] [HasTupleEqualizer[S.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ A.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ A.X)] [HasTupleEqualizer[A.X,k,n]]

local notation "L[" X "]" => higherInfinitesimalsTuple X k n

private def pairedCoordinate (s : PullbackCone (map k n f) (map k n g)) (i : Fin n) :
    s.pt ⟶ P.X :=
  h.lift (s.fst ≫ coord R.X k n i) (s.snd ≫ coord S.X k n i) (by
    simpa only [Category.assoc, map_coord] using
      congrArg (fun a : s.pt ⟶ L[A.X] ↦ a ≫ coord A.X k n i) s.condition)

private theorem pairedCoordinate_fst (s : PullbackCone (map k n f) (map k n g)) (i : Fin n) :
    pairedCoordinate k n h s i ≫ p.hom = s.fst ≫ coord R.X k n i :=
  h.lift_fst _ _ _

private theorem pairedCoordinate_snd (s : PullbackCone (map k n f) (map k n g)) (i : Fin n) :
    pairedCoordinate k n h s i ≫ q.hom = s.snd ≫ coord S.X k n i :=
  h.lift_snd _ _ _

private theorem pairedCoordinate_equations (s : PullbackCone (map k n f) (map k n g))
    (word : Fin (k + 1) → Fin n) : (∏ j, pairedCoordinate k n h s (word j)) = 0 := by
  apply (pullbackRing_monomial_eq_zero_iff k n h _ word).2
  constructor
  · simpa only [pairedCoordinate_fst] using prod_coord R.X k n s.fst word
  · simpa only [pairedCoordinate_snd] using prod_coord S.X k n s.snd word

variable [HasProduct (fun _ : Fin n ↦ P.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ P.X)] [HasTupleEqualizer[P.X,k,n]]

include h in
/-- If the ring maps `p`, `q`, `f`, `g` form a pullback on carriers, the maps they induce on
chosen higher tuple loci form a pullback. Its lift pairs each compatible coordinate in the
carrier pullback and then lifts through the tuple equalizer. -/
theorem isPullback_map : IsPullback (map k n p) (map k n q) (map k n f) (map k n g) := by
  have w : map k n p ≫ map k n f = map k n q ≫ map k n g :=
    (map_comp k n p f).symm.trans
      ((congrArg (map k n) (CommRingObjCat.hom_ext h.w)).trans (map_comp k n q g))
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s ↦ lift P.X k n (pairedCoordinate k n h s) (pairedCoordinate_equations k n h s))
    ?_ ?_ ?_⟩⟩
  · intro s
    apply hom_ext R.X k n
    intro i
    simp only [Category.assoc, map_coord, lift_coord_assoc, pairedCoordinate_fst]
  · intro s
    apply hom_ext S.X k n
    intro i
    simp only [Category.assoc, map_coord, lift_coord_assoc, pairedCoordinate_snd]
  · intro s m hm hn
    apply hom_ext P.X k n
    intro i
    apply h.hom_ext
    · simpa only [Category.assoc, PullbackCone.mk_fst, map_coord, lift_coord_assoc,
        pairedCoordinate_fst] using congrArg (fun a : s.pt ⟶ L[R.X] ↦ a ≫ coord R.X k n i) hm
    · simpa only [Category.assoc, PullbackCone.mk_snd, map_coord, lift_coord_assoc,
        pairedCoordinate_snd] using congrArg (fun a : s.pt ⟶ L[S.X] ↦ a ≫ coord S.X k n i) hn

variable [HasPullback (map k n f) (map k n g)]

/-- The higher tuple locus of a carrier pullback of ring morphisms is canonically isomorphic
to the chosen pullback of the factor loci over the common target locus. -/
def pullbackRingIso : L[P.X] ≅ pullback (map k n f) (map k n g) :=
  (isPullback_map k n h).isoPullback

/-- The first projection of the comparison is the locus map induced by the left ring leg. -/
@[reassoc (attr := simp)]
theorem pullbackRingIso_hom_fst :
    (pullbackRingIso k n h).hom ≫ pullback.fst (map k n f) (map k n g) = map k n p :=
  IsPullback.isoPullback_hom_fst _

/-- The second projection of the comparison is the locus map induced by the right ring leg. -/
@[reassoc (attr := simp)]
theorem pullbackRingIso_hom_snd :
    (pullbackRingIso k n h).hom ≫ pullback.snd (map k n f) (map k n g) = map k n q :=
  IsPullback.isoPullback_hom_snd _

/-- Projecting the inverse comparison along the left ring leg recovers the left tuple. -/
@[reassoc (attr := simp)]
theorem pullbackRingIso_inv_map_fst :
    (pullbackRingIso k n h).inv ≫ map k n p = pullback.fst (map k n f) (map k n g) :=
  IsPullback.isoPullback_inv_fst _

/-- Projecting the inverse comparison along the right ring leg recovers the right tuple. -/
@[reassoc (attr := simp)]
theorem pullbackRingIso_inv_map_snd :
    (pullbackRingIso k n h).inv ≫ map k n q = pullback.snd (map k n f) (map k n g) :=
  IsPullback.isoPullback_inv_snd _

end CategoryTheory.higherInfinitesimalsTuple
