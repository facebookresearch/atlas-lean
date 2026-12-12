/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.ParallelMaps.Coordinates
public import MathlibExt.AlgebraicTopology.SingularHomology.ParallelMaps.Cancellation
import Mathlib.Tactic

/-!
# The signed map of the overlap in Mayer–Vietoris coordinates
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology AlgebraicTopology.OrderedTwoSetCover
open TopPair
namespace HomotopyCoequalizer
universe u
variable {X Y : TopCat.{u}} (f g : X ⟶ Y) (R : AddCommGrpCat.{u}) (n : ℤ)

abbrev mvA := ((theory R).mayerVietorisToPiecesNatTrans n).app (cover f g)
abbrev mvB := ((theory R).mayerVietorisToUnionNatTrans n).app (cover f g)
abbrev mvD := ((theory R).mayerVietorisBoundaryNatTrans n).app (cover f g)

set_option backward.isDefEq.respectTransparency false in
private lemma column (t : X ⟶ interFunctor.obj (cover f g)) (k : X ⟶ Y)
    (hl : t ≫ interToLeft.app (cover f g) ≫ yFrom f g = k)
    (hr : t ≫ interToRight.app (cover f g) ≫ xFrom f g = 𝟙 X) :
    (H R n).map t ≫ mvA f g R n = (H R n).map k ≫ p₀ f g R n - p₁ f g R n := by
  have l : (H R n).map t ≫ (H R n).map (interToLeft.app (cover f g)) =
      (H R n).map k ≫ (yIso f g R n).inv := by
    apply (cancel_mono (yIso f g R n).hom).mp; simp only [Category.assoc, Iso.inv_hom_id,
      Category.comp_id]; change _ ≫ _ ≫ (H R n).map (yFrom f g) = _
    rw [← Functor.map_comp, ← Functor.map_comp, hl]
  have r : (H R n).map t ≫ (H R n).map (interToRight.app (cover f g)) = (xIso f g R n).inv := by
    apply (cancel_mono (xIso f g R n).hom).mp; rw [Iso.inv_hom_id, Category.assoc]
    change _ ≫ _ ≫ (H R n).map (xFrom f g) = _; rw [← Functor.map_comp, ← Functor.map_comp, hr]
    exact (H R n).map_id _
  change _ ≫ biprod.lift _ (-_) = _
  apply biprod.hom_ext
  · simp only [p₀,p₁,Preadditive.sub_comp,Category.assoc,biprod.lift_fst]
    erw [biprod.inl_fst,biprod.inr_fst]; simp only [Category.comp_id,comp_zero,sub_zero]; exact l
  · simp only [p₀,p₁,Preadditive.sub_comp,Category.assoc,biprod.lift_snd,Preadditive.comp_neg]
    erw [biprod.inl_snd,biprod.inr_snd]; simp only [comp_zero,Category.comp_id,zero_sub]; rw [r]

set_option backward.isDefEq.respectTransparency false in
lemma col₀ : w₀ f g R n ≫ mvA f g R n = (H R n).map f ≫ p₀ f g R n - p₁ f g R n :=
  column f g R n _ f (by rw [Category.assoc]; exact left_zero ..)
    (by rw [Category.assoc]; exact right_zero ..)
set_option backward.isDefEq.respectTransparency false in
lemma col₁ : w₁ f g R n ≫ mvA f g R n = (H R n).map g ≫ p₀ f g R n - p₁ f g R n :=
  column f g R n _ g (by rw [Category.assoc]; exact left_one ..)
    (by rw [Category.assoc]; exact right_one ..)

abbrev induced := ((H R n).map f).hom

set_option backward.isDefEq.respectTransparency false in
/-- **The collar intersection map has two endpoint columns with a common negative leg.**
For a homotopy coequalizer of $f,g:X\to Y$, write an intersection class as $(a,b)$ in the
ordered copies of $H_n(X)$, and identify the pieces with $H_n(Y)$ and $H_n(X)$. The first
Mayer–Vietoris map sends $(a,b)$ to $(f_*a+g_*b,-a-b)$. This works with any abelian group
of coefficients.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.48, printed p. 151, for the signed difference after
attachment. The two-column formula for the open cover is derived here. -/
lemma matrix_read (a b : A X R n) : mvA f g R n ((overlapIso f g R n).hom (a,b)) =
    (pieceIso f g R n).hom (Cancellation.sides (induced f R n) (induced g R n) (a,b)) := by
  have c₀ := ConcreteCategory.congr_hom (col₀ f g R n) a
  have c₁ := ConcreteCategory.congr_hom (col₁ f g R n) b
  change mvA f g R n (w₀ f g R n a) = p₀ f g R n (induced f R n a) - p₁ f g R n a at c₀
  change mvA f g R n (w₁ f g R n b) = p₀ f g R n (induced g R n b) - p₁ f g R n b at c₁
  rw [overlap_read, map_add, Cancellation.sides_apply, pieces_read, map_add, map_neg, map_add,
    c₀, c₁]; abel

set_option backward.isDefEq.respectTransparency false in
lemma target_read (b : A Y R n) : mvB f g R n ((pieceIso f g R n).hom (b,0)) = (H R n).map
    (j f g) b := by
  rw [pieces_read, map_zero, add_zero]
  change ((H R n).map (yInto f g) ≫ biprod.inl ≫ biprod.desc _ _) b = _
  rw [biprod.inl_desc]; change ((H R n).map _ ≫ (H R n).map _) b = _
  rw [← Functor.map_comp, left_join]; rfl

end HomotopyCoequalizer
