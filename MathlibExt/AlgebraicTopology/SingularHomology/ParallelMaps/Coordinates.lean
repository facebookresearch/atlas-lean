/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.ParallelMaps.Cover
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerTheory
public import MathlibExt.AlgebraicTopology.EilenbergSteenrod.MayerVietorisExact
public import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Tactic

/-!
# Homology coordinates for the two collars
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology AlgebraicTopology.OrderedTwoSetCover
open TopPair
namespace HomotopyCoequalizer
universe u
variable {X Y : TopCat.{u}} (f g : X ⟶ Y) (R : AddCommGrpCat.{u}) (n : ℤ)

abbrev theory := singularHomologyIntData.{u} AddCommGrpCat.{u} R
abbrev H := (theory R).H n
abbrev AZ := (H R n).obj (cover f g).X
abbrev AW := (H R n).obj (interFunctor.obj (cover f g))
abbrev AP := ((theory R).mayerVietorisPiecesFunctor n).obj (cover f g)

private lemma sum_preserved : PreservesColimitsOfShape (Discrete WalkingPair) (H R n) := by
  by_cases hz : n < 0
  · have h : IsZero (H R n) := by
      rw [Functor.isZero_iff]; exact fun Z => isZero_singularHomologyIntFunctor_of_neg _ R n hz Z
    exact (H R n).preservesColimitsOfShape_of_isZero h _
  · lift n to ℕ using (by omega : 0 ≤ n)
    let N := (singularHomologyFunctor.{u} AddCommGrpCat.{u} n).obj R
    let : PreservesColimitsOfShape (Discrete WalkingPair) N :=
      preservesColimitsOfShape_of_equiv
        (Discrete.equivalence (Equiv.ulift.{u} (α := WalkingPair))) _
    exact preservesColimitsOfShape_of_natIso (singularHomologyNatToIntIso AddCommGrpCat R n).symm

variable (X) in
private def sumLim : IsColimit (BinaryCofan.mk ((H R n).map (in₀ X)) ((H R n).map (in₁ X))) := by
  letI := sum_preserved R n
  exact mapIsColimitOfPreservesOfIsColimit (H R n) _ _ (TopCat.binaryCofanIsColimit X X)

variable (X) in
@[no_expose] def sumIso : (H R n).obj X ⊞ (H R n).obj X ≅ (H R n).obj (sumX X) :=
  (BinaryBiproduct.isColimit _ _).coconePointUniqueUpToIso (sumLim X R n)

lemma sum_left : biprod.inl ≫ (sumIso X R n).hom = (H R n).map (in₀ X) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (BinaryBiproduct.isColimit _ _) (sumLim X R n)
    ⟨WalkingPair.left⟩
lemma sum_right : biprod.inr ≫ (sumIso X R n).hom = (H R n).map (in₁ X) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (BinaryBiproduct.isColimit _ _) (sumLim X R n)
    ⟨WalkingPair.right⟩

abbrev yIso := (theory R).absoluteIsoOfHomotopyEquiv (X := leftFunctor.obj (cover f g))
  (Y := Y) (collarEquiv f.hom g.hom) n
abbrev xIso := (theory R).absoluteIsoOfHomotopyEquiv (X := rightFunctor.obj (cover f g))
  (Y := X) (tubeEquiv f.hom g.hom) n
abbrev wIso := (theory R).absoluteIsoOfHomotopyEquiv (X := interFunctor.obj (cover f g))
  (Y := sumX X) (overlapEquiv f.hom g.hom) n

abbrev A (X : TopCat.{u}) (R : AddCommGrpCat.{u}) (n : ℤ) := (H R n).obj X

def overlapIso : AddCommGrpCat.of ((A X R n) × (A X R n)) ≅ AW f g R n :=
  (AddCommGrpCat.biprodIsoProd _ _).symm ≪≫ sumIso X R n ≪≫ (wIso f g R n).symm

def pieceIso : AddCommGrpCat.of ((A Y R n) × (A X R n)) ≅ AP f g R n :=
  (AddCommGrpCat.biprodIsoProd _ _).symm ≪≫ biprod.mapIso (yIso f g R n).symm (xIso f g R n).symm

abbrev w₀ := (H R n).map (in₀ X ≫ wInto f g)
abbrev w₁ := (H R n).map (in₁ X ≫ wInto f g)
abbrev p₀ : A Y R n ⟶ AP f g R n := (yIso f g R n).inv ≫ biprod.inl
abbrev p₁ : A X R n ⟶ AP f g R n := (xIso f g R n).inv ≫ biprod.inr

private lemma prod_read {B C D : AddCommGrpCat.{u}} (k : B ⊞ C ⟶ D) (a : B) (b : C) :
    k ((AddCommGrpCat.biprodIsoProd B C).inv (a,b)) =
      (biprod.inl ≫ k) a + (biprod.inr ≫ k) b := by
  have e : biprod.desc (biprod.inl ≫ k) (biprod.inr ≫ k) = k := by apply biprod.hom_ext' <;> simp
  have d := AddCommGrpCat.biprodIsoProd_inv_comp_desc (biprod.inl ≫ k) (biprod.inr ≫ k)
  rw [e] at d; exact ConcreteCategory.congr_hom d (a,b)

/-- **An overlap class is the sum of its two marked slice classes.** Under the coordinate
isomorphism from two copies of $H_n(X)$ to the homology of the collar intersection, $(a,b)$
represents the sum of $a$ included on the time-one-quarter slice and $b$ included on the
time-three-quarters slice. The statement holds for arbitrary abelian coefficients.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.48, printed p. 151, for the two end summands.
The coordinate readout on the open overlap is derived here. -/
lemma overlap_read (a b : A X R n) : (overlapIso f g R n).hom (a,b) =
    w₀ f g R n a + w₁ f g R n b := by
  change ((sumIso X R n).hom ≫ (wIso f g R n).inv) ((AddCommGrpCat.biprodIsoProd _ _).inv (a,b)) = _
  rw [prod_read, ← Category.assoc, ← Category.assoc, sum_left, sum_right]
  simp only [w₀,w₁,Functor.map_comp]; rfl

lemma pieces_read (b : A Y R n) (a : A X R n) : (pieceIso f g R n).hom (b,a) =
    p₀ f g R n b + p₁ f g R n a := by
  change (biprod.map (yIso f g R n).inv (xIso f g R n).inv)
    ((AddCommGrpCat.biprodIsoProd _ _).inv (b,a)) = _
  rw [prod_read, biprod.inl_map, biprod.inr_map]; rfl

end HomotopyCoequalizer
