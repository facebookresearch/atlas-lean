/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.HigherTupleRingMap

/-!
# Higher infinitesimal tuples of product rings

If the projections of a commutative ring object exhibit its underlying object as a product,
then a tuple in that ring satisfies the degree-`k+1` equations exactly when both projections
satisfy them. The resulting comparison identifies the tuple locus with the chosen Cartesian
product of the two factor loci.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.higherInfinitesimalsTuple

open Category Limits MonoidalCategory Opposite
open CartesianMonoidalCategory (fst snd toUnit)
open scoped CommRingObj RingObj

universe v u

local notation "HasTupleEqualizer[" R "," k "," n "]" =>
  HasEqualizer
    (PolynomialLocus.tupleMap R (Int.castRingHom (𝟙_ _ ⟶ R))
      (higherInfinitesimalEquations k n))
    (toUnit (∏ᶜ fun _ : Fin n ↦ R) ≫ PolynomialLocus.zeroPoint R (Fin (k + 1) → Fin n))

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  (k n : ℕ) {P R S : CommRingObjCat C}
  (p : P ⟶ R) (q : P ⟶ S) (h : IsLimit (BinaryFan.mk p.hom q.hom))

include h in
/-- For a chosen carrier product with ring projections `p` and `q`, a word of degree `k+1`
vanishes on a generalized tuple precisely when it vanishes after each projection. -/
theorem productRing_monomial_eq_zero_iff {T : C} (x : Fin n → (T ⟶ P.X))
    (word : Fin (k + 1) → Fin n) :
    (∏ j, x (word j)) = 0 ↔
      (∏ j, x (word j) ≫ p.hom) = 0 ∧ (∏ j, x (word j) ≫ q.hom) = 0 := by
  let left : (T ⟶ P.X) →+* (T ⟶ R.X) := ((yonedaCommRing.map p).app (op T)).hom
  let right : (T ⟶ P.X) →+* (T ⟶ S.X) := ((yonedaCommRing.map q).app (op T)).hom
  have lp : left (∏ j, x (word j)) = ∏ j, x (word j) ≫ p.hom := map_prod left _ _
  have rp : right (∏ j, x (word j)) = ∏ j, x (word j) ≫ q.hom := map_prod right _ _
  rw [← lp, ← rp, ← left.map_zero, ← right.map_zero]
  refine ⟨fun eq ↦ ⟨congrArg left eq, congrArg right eq⟩, fun ⟨hl, hr⟩ ↦ ?_⟩
  exact BinaryFan.IsLimit.hom_ext h hl hr

variable [HasProduct (fun _ : Fin n ↦ R.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ R.X)] [HasTupleEqualizer[R.X,k,n]]
  [HasProduct (fun _ : Fin n ↦ S.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ S.X)] [HasTupleEqualizer[S.X,k,n]]

local notation "L[" A "]" => higherInfinitesimalsTuple A k n

private def pairedCoordinate (i : Fin n) : L[R.X] ⊗ L[S.X] ⟶ P.X :=
  BinaryFan.IsLimit.lift h (fst _ _ ≫ coord R.X k n i) (snd _ _ ≫ coord S.X k n i)

private theorem pairedCoordinate_fst (i : Fin n) :
    pairedCoordinate k n p q h i ≫ p.hom = fst _ _ ≫ coord R.X k n i :=
  BinaryFan.IsLimit.lift_fst h _ _

private theorem pairedCoordinate_snd (i : Fin n) :
    pairedCoordinate k n p q h i ≫ q.hom = snd _ _ ≫ coord S.X k n i :=
  BinaryFan.IsLimit.lift_snd h _ _

private theorem pairedCoordinate_equations (word : Fin (k + 1) → Fin n) :
    (∏ j, pairedCoordinate k n p q h (word j)) = 0 := by
  apply (productRing_monomial_eq_zero_iff k n p q h _ word).2
  constructor
  · simp only [pairedCoordinate_fst]
    exact prod_coord R.X k n (fst L[R.X] L[S.X]) word
  · simp only [pairedCoordinate_snd]
    exact prod_coord S.X k n (snd L[R.X] L[S.X]) word

variable [HasProduct (fun _ : Fin n ↦ P.X)]
  [HasProduct (fun _ : Fin (k + 1) → Fin n ↦ P.X)] [HasTupleEqualizer[P.X,k,n]]

/-- Given ring morphisms `p : P ⟶ R` and `q : P ⟶ S` whose underlying maps form a limiting
binary fan, the locus `D_k(n)` of `P` is isomorphic to the chosen Cartesian product of the
factor loci. The forward map pairs the induced maps on loci. The inverse pairs each
coordinate through the carrier product and lifts the resulting solution tuple. -/
@[no_expose]
def productRingIso : L[P.X] ≅ L[R.X] ⊗ L[S.X] where
  hom := CartesianMonoidalCategory.lift (map k n p) (map k n q)
  inv := lift P.X k n (pairedCoordinate k n p q h) (pairedCoordinate_equations k n p q h)
  hom_inv_id := by
    apply hom_ext P.X k n
    intro i
    apply BinaryFan.IsLimit.hom_ext h
    · change ((_ ≫ _) ≫ coord P.X k n i) ≫ p.hom = _
      simp only [Category.assoc, lift_coord_assoc, pairedCoordinate_fst,
        CartesianMonoidalCategory.lift_fst_assoc, map_coord, Category.id_comp, BinaryFan.mk_fst]
    · change ((_ ≫ _) ≫ coord P.X k n i) ≫ q.hom = _
      simp only [Category.assoc, lift_coord_assoc, pairedCoordinate_snd,
        CartesianMonoidalCategory.lift_snd_assoc, map_coord, Category.id_comp, BinaryFan.mk_snd]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · apply hom_ext R.X k n
      intro i
      simp only [Category.assoc, CartesianMonoidalCategory.lift_fst_assoc, map_coord,
        lift_coord_assoc, pairedCoordinate_fst, Category.id_comp]
    · apply hom_ext S.X k n
      intro i
      simp only [Category.assoc, CartesianMonoidalCategory.lift_snd_assoc, map_coord,
        lift_coord_assoc, pairedCoordinate_snd, Category.id_comp]

/-- The first projection of the comparison is the locus map induced by `p`. -/
@[reassoc (attr := simp)]
theorem productRingIso_hom_fst : (productRingIso k n p q h).hom ≫ fst _ _ = map k n p :=
  CartesianMonoidalCategory.lift_fst _ _

/-- The second projection of the comparison is the locus map induced by `q`. -/
@[reassoc (attr := simp)]
theorem productRingIso_hom_snd : (productRingIso k n p q h).hom ≫ snd _ _ = map k n q :=
  CartesianMonoidalCategory.lift_snd _ _

/-- The inverse comparison followed by the map induced by `p` recovers the first input tuple. -/
@[reassoc (attr := simp)]
theorem productRingIso_inv_map_fst : (productRingIso k n p q h).inv ≫ map k n p = fst _ _ := by
  rw [← productRingIso_hom_fst k n p q h, Iso.inv_hom_id_assoc]

/-- The inverse comparison followed by the map induced by `q` recovers the second input tuple. -/
@[reassoc (attr := simp)]
theorem productRingIso_inv_map_snd : (productRingIso k n p q h).inv ≫ map k n q = snd _ _ := by
  rw [← productRingIso_hom_snd k n p q h, Iso.inv_hom_id_assoc]

end CategoryTheory.higherInfinitesimalsTuple
