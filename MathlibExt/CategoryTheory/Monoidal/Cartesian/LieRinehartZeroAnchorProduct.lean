/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.LieRinehartMorphism
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan

/-!
# Binary products of zero-anchor internal Lie–Rinehart algebras

A carrier product with internal linear projections supports the componentwise bracket of
two zero-anchor Lie–Rinehart algebras. The product with zero anchor is limiting in the
whole category over the fixed scalar map: a morphism into either factor already forces
the anchor of its source to vanish.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj CommRingObj ModuleObj

namespace CategoryTheory.LieRinehartObjCat

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R A : C} [RingObj R] [CommRingObj A] {i : R ⟶ A} [IsRingHom i]
  {L M : LieRinehartObjCat i} {P : ModuleObjCat A}

/-- An arrow into a zero-anchor Lie–Rinehart algebra forces the source anchor to vanish. -/
theorem anchor_eq_zero_of_hom (f : L ⟶ M) (hM : M.anchor = 0) : L.anchor = 0 := by
  rw [f.map_anchor, hM, AddMonObj.comp_zero]

variable (p : P ⟶ L.carrier) (q : P ⟶ M.carrier)
  (h : IsLimit (BinaryFan.mk p.hom q.hom))

include h in
/-- Carrier maps into the product are determined by their two projected maps. -/
theorem carrierProduct_hom_ext {T : C} {k l : T ⟶ P.X}
    (hp : k ≫ p.hom = l ≫ p.hom) (hq : k ≫ q.hom = l ≫ q.hom) : k = l :=
  BinaryFan.IsLimit.hom_ext h hp hq

/-- The bracket on the carrier product is the pairing of the projected brackets. -/
def productBracket : P.X ⊗ P.X ⟶ P.X :=
  BinaryFan.IsLimit.lift h ((p.hom ⊗ₘ p.hom) ≫ L.bracket) ((q.hom ⊗ₘ q.hom) ≫ M.bracket)

/-- The bracket of generalized sections projects to the first factor's bracket. -/
@[reassoc] theorem productBracket_fst {T : C} (x y : T ⟶ P.X) :
    lift x y ≫ productBracket p q h ≫ p.hom =
      lift (x ≫ p.hom) (y ≫ p.hom) ≫ L.bracket := by
  have hp : productBracket p q h ≫ p.hom = (p.hom ⊗ₘ p.hom) ≫ L.bracket :=
    BinaryFan.IsLimit.lift_fst h _ _
  rw [hp, lift_map_assoc]

/-- The bracket of generalized sections projects to the second factor's bracket. -/
@[reassoc] theorem productBracket_snd {T : C} (x y : T ⟶ P.X) :
    lift x y ≫ productBracket p q h ≫ q.hom =
      lift (x ≫ q.hom) (y ≫ q.hom) ≫ M.bracket := by
  have hq : productBracket p q h ≫ q.hom = (q.hom ⊗ₘ q.hom) ≫ M.bracket :=
    BinaryFan.IsLimit.lift_snd h _ _
  rw [hq, lift_map_assoc]

variable (hL : L.anchor = 0) (hM : M.anchor = 0)

/-- Equip the product carrier with its componentwise bracket and zero anchor. -/
def ofCarrierProduct : LieRinehartObjCat i where
  carrier := P
  bracket := productBracket p q h
  anchor := 0
  laws := by
    refine
      { add_lie := fun x y z ↦ ?_
        lie_add := fun x y z ↦ ?_
        lie_self := fun x ↦ ?_
        leibniz_lie := fun x y z ↦ ?_
        anchor_add_left := fun _ _ _ ↦ by simp only [AddMonObj.comp_zero, add_zero]
        anchor_add_right := fun _ _ _ ↦ by simp only [AddMonObj.comp_zero, add_zero]
        anchor_leibniz_lie := fun _ _ _ ↦ by simp only [AddMonObj.comp_zero, add_zero]
        anchor_smul_left := fun _ _ _ ↦ by simp only [AddMonObj.comp_zero, mul_zero]
        anchor_mul := fun _ _ _ ↦ by simp only [AddMonObj.comp_zero, mul_zero, zero_mul, add_zero]
        lie_smul := fun x y a ↦ ?_
        anchor_algebraMap := fun _ _ ↦ AddMonObj.comp_zero _ }
    · apply carrierProduct_hom_ext p q h
      · simpa only [Category.assoc, productBracket_fst, AddMonObj.add_comp] using
          L.laws.add_lie (x ≫ p.hom) (y ≫ p.hom) (z ≫ p.hom)
      · simpa only [Category.assoc, productBracket_snd, AddMonObj.add_comp] using
          M.laws.add_lie (x ≫ q.hom) (y ≫ q.hom) (z ≫ q.hom)
    · apply carrierProduct_hom_ext p q h
      · simpa only [Category.assoc, productBracket_fst, AddMonObj.add_comp] using
          L.laws.lie_add (x ≫ p.hom) (y ≫ p.hom) (z ≫ p.hom)
      · simpa only [Category.assoc, productBracket_snd, AddMonObj.add_comp] using
          M.laws.lie_add (x ≫ q.hom) (y ≫ q.hom) (z ≫ q.hom)
    · apply carrierProduct_hom_ext p q h
      · simpa only [Category.assoc, productBracket_fst, AddMonObj.zero_comp] using
          L.laws.lie_self (x ≫ p.hom)
      · simpa only [Category.assoc, productBracket_snd, AddMonObj.zero_comp] using
          M.laws.lie_self (x ≫ q.hom)
    · apply carrierProduct_hom_ext p q h
      · simpa only [Category.assoc, productBracket_fst, AddMonObj.add_comp] using
          L.laws.leibniz_lie (x ≫ p.hom) (y ≫ p.hom) (z ≫ p.hom)
      · simpa only [Category.assoc, productBracket_snd, AddMonObj.add_comp] using
          M.laws.leibniz_lie (x ≫ q.hom) (y ≫ q.hom) (z ≫ q.hom)
    · simp only [AddMonObj.comp_zero, zero_smul, add_zero]
      apply carrierProduct_hom_ext p q h
      · simpa only [Category.assoc, productBracket_fst, IsModHom.map_smul, hL,
          AddMonObj.comp_zero, zero_smul, add_zero] using
          L.laws.lie_smul (x ≫ p.hom) (y ≫ p.hom) a
      · simpa only [Category.assoc, productBracket_snd, IsModHom.map_smul, hM,
          AddMonObj.comp_zero, zero_smul, add_zero] using
          M.laws.lie_smul (x ≫ q.hom) (y ≫ q.hom) a

/-- The product anchor is the zero map. -/
@[simp] theorem ofCarrierProduct_anchor : (ofCarrierProduct p q h hL hM).anchor = 0 := rfl

/-- The first projection of the zero-anchor product is the supplied module projection. -/
def productFst : ofCarrierProduct p q h hL hM ⟶ L :=
  Hom.ofPointLaws p (fun _ x y ↦ productBracket_fst p q h x y) (fun _ x a ↦ by
    rw [ofCarrierProduct_anchor, hL, AddMonObj.comp_zero, AddMonObj.comp_zero])

/-- The second projection of the zero-anchor product is the supplied module projection. -/
def productSnd : ofCarrierProduct p q h hL hM ⟶ M :=
  Hom.ofPointLaws q (fun _ x y ↦ productBracket_snd p q h x y) (fun _ x a ↦ by
    rw [ofCarrierProduct_anchor, hM, AddMonObj.comp_zero, AddMonObj.comp_zero])

@[simp] theorem productFst_linear : (productFst p q h hL hM).linear = p := rfl

@[simp] theorem productSnd_linear : (productSnd p q h hL hM).linear = q := rfl

/-- Pair arbitrary Lie–Rinehart arrows into two zero-anchor factors using the carrier lift. -/
def productLift {K : LieRinehartObjCat i} (a : K ⟶ L) (b : K ⟶ M) :
    K ⟶ ofCarrierProduct p q h hL hM := by
  let k : K.carrier.X ⟶ P.X := BinaryFan.IsLimit.lift h a.linear.hom b.linear.hom
  have kp : k ≫ p.hom = a.linear.hom := BinaryFan.IsLimit.lift_fst h _ _
  have kq : k ≫ q.hom = b.linear.hom := BinaryFan.IsLimit.lift_snd h _ _
  let kLin : K.carrier ⟶ P := ModuleObjCat.Hom.ofPointLaws k
    (fun x y ↦ by
      apply carrierProduct_hom_ext p q h
      · simp only [Category.assoc, AddMonObj.add_comp, kp]
      · simp only [Category.assoc, AddMonObj.add_comp, kq])
    (fun r x ↦ by
      apply carrierProduct_hom_ext p q h
      · simp only [Category.assoc, IsModHom.map_smul, kp]
      · simp only [Category.assoc, IsModHom.map_smul, kq])
  refine Hom.ofPointLaws kLin (fun _ x y ↦ ?_) (fun _ x c ↦ ?_)
  · change lift x y ≫ K.bracket ≫ k = lift (x ≫ k) (y ≫ k) ≫ productBracket p q h
    apply carrierProduct_hom_ext p q h
    · simpa only [Category.assoc, kp, productBracket_fst] using a.map_bracket_apply x y
    · simpa only [Category.assoc, kq, productBracket_snd] using b.map_bracket_apply x y
  · change lift x c ≫ K.anchor = lift (x ≫ k) c ≫ (0 : P.X ⊗ A ⟶ A)
    rw [anchor_eq_zero_of_hom a hL, AddMonObj.comp_zero, AddMonObj.comp_zero]

/-- The paired arrow has the literal ambient binary-product lift as its carrier map. -/
@[simp] theorem productLift_hom {K : LieRinehartObjCat i} (a : K ⟶ L) (b : K ⟶ M) :
    (productLift p q h hL hM a b).linear.hom =
      BinaryFan.IsLimit.lift h a.linear.hom b.linear.hom := rfl

/-- The two projections exhibit a binary product in the full fixed-scalar category. -/
def isLimit_carrierProductFan : IsLimit (BinaryFan.mk (productFst p q h hL hM)
    (productSnd p q h hL hM)) := by
  refine BinaryFan.IsLimit.mk _ (fun a b ↦ productLift p q h hL hM a b) ?_ ?_ ?_
  · intro K a b
    apply hom_ext
    exact BinaryFan.IsLimit.lift_fst h _ _
  · intro K a b
    apply hom_ext
    exact BinaryFan.IsLimit.lift_snd h _ _
  · intro K a b k ha hb
    apply hom_ext
    apply carrierProduct_hom_ext p q h
    · exact (congrArg (fun f ↦ f.linear.hom) ha).trans (BinaryFan.IsLimit.lift_fst h _ _).symm
    · exact (congrArg (fun f ↦ f.linear.hom) hb).trans (BinaryFan.IsLimit.lift_snd h _ _).symm

end CategoryTheory.LieRinehartObjCat
