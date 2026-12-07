/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CupProductLowDegree
import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CupOneTwoFunctoriality
import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CupOneAnyAssociativity
import MathlibExt.AlgebraicTopology.SimplicialObject.AlexanderWhitney.Counit
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.GroupTheory.Perm.Sign
meta import Mathlib.Tactic.Ring
meta import Mathlib.Tactic.NormNum

/-!
# Positive cup coordinates and a nonidentity group pullback

The first character on `C₂ × C₂` and the square of the second character give a degree-(1,2)
cup cocycle with trivial `ZMod 2` coefficients. Its ordered basis value is one tensor one;
changing the first basis input makes the coordinate zero. The canonical degree-three class
is the product of the degree-one and degree-two classes through both cup APIs. A coordinate
swap is a genuine nonidentity group map and changes the detected cocycle value to zero.
The basis coordinate proves that the cup cocycle is nonzero.
-/

open CategoryTheory MonoidalCategory groupCohomology
open scoped TensorProduct

noncomputable section
set_option autoImplicit false

namespace CupOneTwoCoordinateTests

private abbrev R := ZMod 2
private abbrev G := Multiplicative (R × R)
private abbrev A : Rep R G := Rep.trivial R G R
private abbrev T : Rep R G := A ⊗ A

private def first : cocycles₁ A :=
  ⟨fun g => g.toAdd.1, (mem_cocycles₁_iff _).2 (fun g h => by
    change g.toAdd.1 + h.toAdd.1 = h.toAdd.1 + g.toAdd.1
    exact add_comm _ _)⟩

private def secondSquare : cocycles₂ A :=
  ⟨fun p => p.1.toAdd.2 * p.2.toAdd.2, (mem_cocycles₂_iff _).2 (fun g h j => by
    change (g.toAdd.2 + h.toAdd.2) * j.toAdd.2 + g.toAdd.2 * h.toAdd.2 =
      h.toAdd.2 * j.toAdd.2 + g.toAdd.2 * (h.toAdd.2 + j.toAdd.2)
    ring)⟩

private def e₁ : G := Multiplicative.ofAdd (1, 0)
private def e₂ : G := Multiplicative.ofAdd (0, 1)
private def product : cocycles₃ T := cupCocycleOneTwo A A first secondSquare
private def coordinate : T →ₗ[R] R := (TensorProduct.lid R R).toLinearMap

private lemma product_basis : coordinate (product (e₁, e₂, e₂)) = 1 := by
  change (TensorProduct.lid R R) ((1 : R) ⊗ₜ[R] (1 : R)) = 1
  simp [smul_eq_mul]

example : coordinate (product (e₁, e₂, e₂)) = 1 := product_basis

example : coordinate (product (e₂, e₂, e₂)) = 0 := by
  change (TensorProduct.lid R R) ((0 : R) ⊗ₜ[R] (1 : R)) = 0
  simp

example : product ≠ 0 := by
  intro h
  have hz := congrArg (fun z : cocycles₃ T => coordinate (z (e₁, e₂, e₂))) h
  rw [product_basis] at hz
  have hzero : coordinate ((0 : cocycles₃ T) (e₁, e₂, e₂)) = 0 := by
    change coordinate 0 = 0
    exact map_zero _
  exact one_ne_zero (hz.trans hzero)

example : cupOneTwo A A (H1π A first) (H2π A secondSquare) = H3π T product :=
  cupOneTwo_H1π_H2π A A first secondSquare

example : (cup G R A A 1 2).hom (H1π A first ⊗ₜ[R] H2π A secondSquare) =
    H3π T product :=
  (cup_one_two_apply G R A A (H1π A first) (H2π A secondSquare)).trans
    (cupOneTwo_H1π_H2π A A first secondSquare)

private abbrev swap : G →* G where
  toFun g := Multiplicative.ofAdd (g.toAdd.2, g.toAdd.1)
  map_one' := rfl
  map_mul' _ _ := rfl

private abbrev coefficientIdentity : Rep.res swap A ⟶ A :=
  Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩

private abbrev tensorIdentity : Rep.res swap T ⟶ T :=
  Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩

example : map (A := T) (B := T) swap (coefficientIdentity ⊗ₘ coefficientIdentity) 3
    (cupOneTwo A A (H1π A first) (H2π A secondSquare)) =
      cupOneTwo A A (map swap coefficientIdentity 1 (H1π A first))
        (map swap coefficientIdentity 2 (H2π A secondSquare)) :=
  map_cupOneTwo_of_hom (k := R) (G := G) (H := G) (A := A) (B := A) (A' := A) (B' := A)
    swap coefficientIdentity coefficientIdentity (H1π A first) (H2π A secondSquare)

example : coordinate (mapCocycles₃ swap tensorIdentity product (e₁, e₂, e₂)) = 0 := by
  have h := congrFun (coe_mapCocycles₃ swap tensorIdentity product) (e₁, e₂, e₂)
  change mapCocycles₃ swap tensorIdentity product (e₁, e₂, e₂) =
    tensorIdentity.hom (product (swap e₁, swap e₂, swap e₂)) at h
  have hc := congrArg coordinate h
  exact hc.trans (by
    change (TensorProduct.lid R R) ((0 : R) ⊗ₜ[R] (0 : R)) = 0
    simp)

end CupOneTwoCoordinateTests

/-!
The sign representation of `S₃` supplies an action-sensitive cup of genuine
coboundaries. Two noncommuting transpositions distinguish the order of its
second and third inputs. The alternating-face unit augmentation and its counit
laws are also exercised on a nonzero constant simplicial module. A final
triple cup starts from cocycles and compares the two class products through
`cupOneAny` and the coefficient associator.
-/

namespace CupOneTwoSignActionTests

private abbrev S := Equiv.Perm (Fin 3)

private def signAction : Representation ℤ S ℤ where
  toFun g := (Equiv.Perm.sign g : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)
  map_one' := by
    ext z
    change (Equiv.Perm.sign (1 : S) : ℤ) * z = z
    simp
  map_mul' g h := by
    ext z
    change (Equiv.Perm.sign (g * h) : ℤ) * z =
      (Equiv.Perm.sign g : ℤ) * ((Equiv.Perm.sign h : ℤ) * z)
    simp only [map_mul, Units.val_mul, mul_assoc]

private abbrev SignA : Rep ℤ S := Rep.of signAction
private def t : S := Equiv.swap (0 : Fin 3) 1
private def s : S := Equiv.swap (1 : Fin 3) 2

private lemma sign_t : (Equiv.Perm.sign t : ℤ) = -1 := by
  exact congrArg (fun z : ℤˣ => (z : ℤ))
    (Equiv.Perm.sign_swap (x := (0 : Fin 3)) (y := 1) (by decide))

private def indicator : S → SignA := fun g => if g = t * s then 1 else 0

private def signOne : cocycles₁ SignA :=
  ⟨d₀₁ SignA (1 : SignA), d₀₁_apply_mem_cocycles₁ (A := SignA) (1 : SignA)⟩

private def signTwo : cocycles₂ SignA :=
  ⟨d₁₂ SignA indicator, d₁₂_apply_mem_cocycles₂ (A := SignA) indicator⟩

private def twistedProduct : cocycles₃ (SignA ⊗ SignA) :=
  cupCocycleOneTwo SignA SignA signOne signTwo

private def twistedCoordinate : (SignA ⊗ SignA) →ₗ[ℤ] ℤ :=
  (TensorProduct.lid ℤ ℤ).toLinearMap

private lemma signOne_t : signOne t = (-2 : ℤ) := by
  change (Equiv.Perm.sign t : ℤ) * 1 - 1 = -2
  norm_num [sign_t]

private lemma signTwo_t_s : signTwo (t, s) = (-1 : ℤ) := by
  have ht : t ≠ t * s := by decide
  have hs : s ≠ t * s := by decide
  change (Equiv.Perm.sign t : ℤ) * indicator s - indicator (t * s) + indicator t = -1
  simp [indicator, ht, hs]

private lemma signTwo_s_t : signTwo (s, t) = 0 := by
  have ht : t ≠ t * s := by decide
  have hs : s ≠ t * s := by decide
  have hst : s * t ≠ t * s := by decide
  change (Equiv.Perm.sign s : ℤ) * indicator t - indicator (s * t) + indicator s = 0
  simp [indicator, ht, hs, hst]

private lemma twisted_product_value : twistedCoordinate (twistedProduct (t, t, s)) = -2 := by
  change (TensorProduct.lid ℤ ℤ)
    (signOne t ⊗ₜ[ℤ] ((Equiv.Perm.sign t : ℤ) * signTwo (t, s))) = -2
  norm_num [signOne_t, signTwo_t_s, sign_t, smul_eq_mul]

example : t * s ≠ s * t := by decide

example : SignA.ρ t (1 : SignA) = (-1 : ℤ) := by
  change (Equiv.Perm.sign t : ℤ) * 1 = -1
  simpa using sign_t

example : twistedCoordinate (twistedProduct (t, t, s)) = -2 := twisted_product_value

example : twistedCoordinate (twistedProduct (t, s, t)) = 0 := by
  change (TensorProduct.lid ℤ ℤ)
    (signOne t ⊗ₜ[ℤ] SignA.ρ t (signTwo (s, t))) = 0
  simp [signTwo_s_t]

example : twistedCoordinate (signOne t ⊗ₜ[ℤ] signTwo (t, s)) = 2 := by
  change (TensorProduct.lid ℤ ℤ) (signOne t ⊗ₜ[ℤ] signTwo (t, s)) = 2
  norm_num [signOne_t, signTwo_t_s, smul_eq_mul]

example : twistedCoordinate (twistedProduct (t, t, s)) ≠
    twistedCoordinate (signOne t ⊗ₜ[ℤ] signTwo (t, s)) := by
  have h : twistedCoordinate (signOne t ⊗ₜ[ℤ] signTwo (t, s)) = 2 := by
    change (TensorProduct.lid ℤ ℤ) (signOne t ⊗ₜ[ℤ] signTwo (t, s)) = 2
    norm_num [signOne_t, signTwo_t_s, smul_eq_mul]
  simpa only [twisted_product_value, h] using (show (-2 : ℤ) ≠ 2 by norm_num)

example : twistedCoordinate
    ((cochainsIso₃ (SignA ⊗ SignA)).hom.hom
      (((inhomogeneousCupPairing S ℤ SignA SignA).pair 1 2).hom
        ((cochainsIso₁ SignA).inv.hom signOne ⊗ₜ[ℤ]
          (cochainsIso₂ SignA).inv.hom signTwo)) (t, t, s)) = -2 := by
  have h := congrFun
    (inhomogeneousCupPairing_one_two S ℤ SignA SignA signOne signTwo) (t, t, s)
  exact (congrArg twistedCoordinate h).trans twisted_product_value

example : twistedProduct ≠ 0 := by
  intro h
  have hv := congrArg
    (fun z : cocycles₃ (SignA ⊗ SignA) => twistedCoordinate (z (t, t, s))) h
  rw [twisted_product_value] at hv
  have hz : twistedCoordinate ((0 : cocycles₃ (SignA ⊗ SignA)) (t, t, s)) = 0 := by
    change twistedCoordinate 0 = 0
    exact map_zero _
  have hbad : (-2 : ℤ) = 0 := hv.trans hz
  norm_num at hbad

end CupOneTwoSignActionTests

namespace CupOneTwoOplaxTests

open AlgebraicTopology.AlexanderWhitney

private abbrev C := ModuleCat.{0} ℤ

noncomputable local instance chainMonoidal : MonoidalCategory (ChainComplex C ℕ) :=
  HomologicalComplex.monoidalCategory C (ComplexShape.down ℕ)

private abbrev F := AlgebraicTopology.alternatingFaceMapComplex C

private def constantPair : SimplicialObject C :=
  (Functor.const (SimplexCategoryᵒᵖ)).obj (ModuleCat.of ℤ (ℤ × ℤ))

example : F.OplaxMonoidal := inferInstance

example : Functor.OplaxMonoidal.η F = alternatingMapCounit (C := C) := rfl

example : Functor.OplaxMonoidal.δ F (𝟙_ (SimplicialObject C)) constantPair =
    alternatingMap (𝟙_ (SimplicialObject C)) constantPair := rfl

example : (Functor.OplaxMonoidal.η F).f 0 = 𝟙 _ := by
  change (alternatingMapCounit (C := C)).f 0 = 𝟙 _
  exact alternatingMapCounit_f_zero

example : (Functor.OplaxMonoidal.η F).f 1 = 0 := by
  change (alternatingMapCounit (C := C)).f (0 + 1) = 0
  exact alternatingMapCounit_f_succ 0

example : ((Functor.OplaxMonoidal.η F).f 0).hom (5 : ℤ) = 5 := by
  change ((alternatingMapCounit (C := C)).f 0).hom (5 : ℤ) = 5
  simp [alternatingMapCounit_f_zero]

example : ((Functor.OplaxMonoidal.η F).f 1).hom (7 : ℤ) = 0 := by
  change ((alternatingMapCounit (C := C)).f (0 + 1)).hom (7 : ℤ) = 0
  simp [alternatingMapCounit_f_succ]

example : Functor.OplaxMonoidal.δ F (𝟙_ (SimplicialObject C)) constantPair ≫
    HomologicalComplex.tensorHom (Functor.OplaxMonoidal.η F) (𝟙 _) ≫
    (HomologicalComplex.leftUnitor (F.obj constantPair)).hom =
      F.map (λ_ constantPair).hom := by
  change alternatingMap (𝟙_ (SimplicialObject C)) constantPair ≫
    HomologicalComplex.tensorHom (alternatingMapCounit (C := C)) (𝟙 _) ≫
    (HomologicalComplex.leftUnitor (F.obj constantPair)).hom = _
  exact alternatingMap_left_counit constantPair

example : Functor.OplaxMonoidal.δ F constantPair (𝟙_ (SimplicialObject C)) ≫
    HomologicalComplex.tensorHom (𝟙 _) (Functor.OplaxMonoidal.η F) ≫
    (HomologicalComplex.rightUnitor (F.obj constantPair)).hom =
      F.map (ρ_ constantPair).hom := by
  change alternatingMap constantPair (𝟙_ (SimplicialObject C)) ≫
    HomologicalComplex.tensorHom (𝟙 _) (alternatingMapCounit (C := C)) ≫
    (HomologicalComplex.rightUnitor (F.obj constantPair)).hom = _
  exact alternatingMap_right_counit constantPair

end CupOneTwoOplaxTests

namespace CupOneTwoCoordinateTests

private def second : cocycles₁ A :=
  ⟨fun g => g.toAdd.2, (mem_cocycles₁_iff _).2 (fun g h => by
    change g.toAdd.2 + h.toAdd.2 = h.toAdd.2 + g.toAdd.2
    exact add_comm _ _)⟩

private def doubleSecond : cocycles₂ T := cupCocycleOneOne A A second second
private def tripleCup : cocycles₃ (A ⊗ T) := cupCocycleOneTwo A T first doubleSecond
private def tripleCoordinate : (A ⊗ T) →ₗ[R] R :=
  coordinate ∘ₗ (TensorProduct.lid R T).toLinearMap

private lemma triple_basis : tripleCoordinate (tripleCup (e₁, e₂, e₂)) = 1 := by
  change (TensorProduct.lid R R) ((TensorProduct.lid R T)
    ((1 : R) ⊗ₜ[R] ((1 : R) ⊗ₜ[R] (1 : R)))) = 1
  simp [smul_eq_mul]

private lemma triple_class :
    (cupOneAny A T 2).hom
      (H1π A first ⊗ₜ[R] (cup G R A A 1 1).hom (H1π A second ⊗ₜ[R] H1π A second)) =
        H3π (A ⊗ T) tripleCup := by
  have hcup : cupOneAny A T 2 = cup G R A T 1 2 := by
    have hdegree : Nat.one_add 2 = (rfl : 1 + 2 = 2 + 1) := Subsingleton.elim _ _
    simp only [cupOneAny, hdegree, HomologicalComplex.homologyIsoOfEq_refl,
      Iso.refl_hom, Category.comp_id]
  rw [hcup, cup_one_one_eq_cupOneOne, cupOneOne_H1π_H1π,
    cup_one_two_apply, cupOneTwo_H1π_H2π]

example : tripleCoordinate (tripleCup (e₁, e₂, e₂)) = 1 := triple_basis

example : tripleCoordinate (tripleCup (e₂, e₂, e₂)) = 0 := by
  change (TensorProduct.lid R R) ((TensorProduct.lid R T)
    ((0 : R) ⊗ₜ[R] ((1 : R) ⊗ₜ[R] (1 : R)))) = 0
  simp

example : (cupOneAny A T 2).hom
    (H1π A first ⊗ₜ[R] (cup G R A A 1 1).hom (H1π A second ⊗ₜ[R] H1π A second)) =
      H3π (A ⊗ T) tripleCup := triple_class

example : (groupCohomology.map (MonoidHom.id G) (α_ A A A).hom 3).hom
    ((cup G R T A 2 1).hom
      ((cupOneAny A A 1).hom (H1π A first ⊗ₜ[R] H1π A second) ⊗ₜ[R] H1π A second)) =
        H3π (A ⊗ T) tripleCup := by
  exact (cupOneAny_assoc_right_one A A A 1
    (H1π A first) (H1π A second) (H1π A second)).trans triple_class

end CupOneTwoCoordinateTests
