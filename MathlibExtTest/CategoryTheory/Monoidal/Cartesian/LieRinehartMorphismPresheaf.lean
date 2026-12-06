/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.LieRinehartMorphism
import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModulePointwise
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.GroupWithZero.WithZero
import Mathlib.Algebra.Polynomial.Derivation

/-!
A formal counterexample to testing the morphism squares only on global elements. Take
presheaves on the one-object category of the monoid `{0,1}`. The module of polynomial derivations
has zero restriction along `0`, so every global section vanishes. Its commutator bracket is
nonzero at the generic pair of sections, whereas the abelian bracket on the same module is zero.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj CommRingObj ModuleObj

namespace LieRinehartMorphismPresheafTest

open Polynomial

private abbrev Indices := SingleObj (WithZero Unit)
private abbrev Ambient := Indicesᵒᵖ ⥤ Type
private abbrev star : Indicesᵒᵖ := Opposite.op (SingleObj.star _)
private abbrev Deriv := Derivation ℚ ℚ[X] ℚ[X]

private abbrev scalarsComm : Indicesᵒᵖ ⥤ CommRingCat :=
  (Functor.const _).obj (CommRingCat.of ℚ)

private abbrev scalarsRing : Indicesᵒᵖ ⥤ RingCat := scalarsComm ⋙ forget₂ CommRingCat RingCat
private abbrev scalars : Ambient := scalarsComm ⋙ forget CommRingCat

local instance : BraidedCategory Ambient := BraidedCategory.ofCartesianMonoidalCategory
local instance : CommRingObj scalars := CommRingObj.ofFunctor scalarsComm

private abbrev sectionPresheaf : PresheafOfModules scalarsRing where
  obj _ := ModuleCat.of ℚ Deriv
  map f := if (show WithZero Unit from f.unop) = 0 then 0 else 𝟙 _
  map_id _ := rfl
  map_comp f g := by
    have h : (show WithZero Unit from (f ≫ g).unop) =
        (show WithZero Unit from f.unop) * (show WithZero Unit from g.unop) := rfl
    by_cases hf : (show WithZero Unit from f.unop) = 0 <;>
      by_cases hg : (show WithZero Unit from g.unop) = 0 <;>
      simp [h, mul_eq_zero, hf, hg] <;> rfl

private abbrev carrier : ModuleObjCat scalars :=
  (ModuleObj.presheafToInternal scalarsRing).obj sectionPresheaf

private lemma sectionMap_apply {J K : Indicesᵒᵖ} (f : J ⟶ K) (d : Deriv) :
    carrier.X.map f d = if (show WithZero Unit from f.unop) = 0 then 0 else d := by
  change sectionPresheaf.map f d = _
  by_cases h : (show WithZero Unit from f.unop) = 0 <;>
    simp only [sectionPresheaf, h, ↓reduceIte] <;> rfl

private abbrev bracketValue (x y : Deriv) : Deriv := ⁅x, y⁆

private def commutator : carrier.X ⊗ carrier.X ⟶ carrier.X where
  app _ := ↾fun p : Deriv × Deriv ↦ bracketValue p.1 p.2
  naturality J K f := by
    ext p
    have compatible (x y : Deriv) :
        bracketValue (carrier.X.map f x) (carrier.X.map f y) =
          carrier.X.map f (bracketValue x y) := by
      rw [sectionMap_apply f x, sectionMap_apply f y, sectionMap_apply f (bracketValue x y)]
      split <;> simp [bracketValue]
    exact compatible p.1 p.2

private abbrev i : scalars ⟶ scalars := 𝟙 _

private def bracketObject : LieRinehartObjCat i where
  carrier := carrier
  bracket := commutator
  anchor := 0
  laws :=
    { add_lie x y z := by
        ext J t
        exact LieRing.add_lie (L := Deriv) (x.app J t) (y.app J t) (z.app J t)
      lie_add x y z := by
        ext J t
        exact LieRing.lie_add (L := Deriv) (x.app J t) (y.app J t) (z.app J t)
      lie_self x := by
        ext J t
        exact LieRing.lie_self (L := Deriv) (x.app J t)
      leibniz_lie x y z := by
        ext J t
        exact LieRing.leibniz_lie (L := Deriv) (x.app J t) (y.app J t) (z.app J t)
      anchor_add_left _ _ _ := by simp
      anchor_add_right _ _ _ := by simp
      anchor_leibniz_lie _ _ _ := by simp
      anchor_smul_left _ _ _ := by simp
      anchor_mul _ _ _ := by simp
      lie_smul x y a := by
        simp only [AddMonObj.comp_zero, zero_smul, add_zero]
        ext J t
        exact LieAlgebra.lie_smul (R := ℚ) (L := Deriv) (a.app J t) (x.app J t) (y.app J t)
      anchor_algebraMap _ _ := AddMonObj.comp_zero _ }

private def abelianObject : LieRinehartObjCat i where
  carrier := carrier
  bracket := 0
  anchor := 0
  laws := IsLieRinehartAlgebra.zero i carrier.X

private abbrev candidate : bracketObject.carrier ⟶ abelianObject.carrier := 𝟙 carrier

/-- Naturality along the zero idempotent forces a global section to vanish. -/
private lemma global_zero (x : 𝟙_ Ambient ⟶ carrier.X) (J : Indicesᵒᵖ) :
    Eq (α := Deriv) (x.app J PUnit.unit) 0 := by
  let e : J ⟶ J := @Quiver.Hom.op Indices _ J.unop J.unop (0 : WithZero Unit)
  have h := congrArg (fun f : PUnit ⟶ Deriv ↦ f PUnit.unit) (x.naturality e)
  change x.app J PUnit.unit = carrier.X.map e (x.app J PUnit.unit) at h
  exact h.trans ((sectionMap_apply e (x.app J PUnit.unit)).trans (by rfl))

/-- The identity between these underlying modules preserves both operations on global elements
but fails the bracket square at the parameter object of two generic sections. -/
example :
    (∀ x y : 𝟙_ Ambient ⟶ carrier.X,
      lift x y ≫ bracketObject.bracket ≫ candidate.hom =
        lift (x ≫ candidate.hom) (y ≫ candidate.hom) ≫ abelianObject.bracket) ∧
    (∀ (x : 𝟙_ Ambient ⟶ carrier.X) (a : 𝟙_ Ambient ⟶ scalars),
      lift x a ≫ bracketObject.anchor = lift (x ≫ candidate.hom) a ≫ abelianObject.anchor) ∧
    ¬ (bracketObject.bracket ≫ candidate.hom =
        (candidate.hom ⊗ₘ candidate.hom) ≫ abelianObject.bracket ∧
      bracketObject.anchor = (candidate.hom ⊗ₘ 𝟙 scalars) ≫ abelianObject.anchor) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    ext J t
    cases t
    change bracketValue (x.app J PUnit.unit) (y.app J PUnit.unit) = (0 : Deriv)
    rw [global_zero x J, global_zero y J]
    exact LieRing.lie_self (L := Deriv) 0
  · intro x a
    change lift x a ≫ (0 : carrier.X ⊗ scalars ⟶ scalars) = _ ≫ 0
    simp
  · intro squares
    have law := (LieRinehartObjCat.hom_squares_iff_pointLaws candidate).mp squares
    have generic := law.1 (carrier.X ⊗ carrier.X) (fst _ _) (snd _ _)
    have bad := congrArg (fun f ↦ (f.app star
      ((Polynomial.derivative' : Deriv), (Polynomial.X : ℚ[X]) • Polynomial.derivative') :
        Deriv) (Polynomial.X : ℚ[X])) generic
    change ⁅(Polynomial.derivative' : Deriv), (Polynomial.X : ℚ[X]) • Polynomial.derivative'⁆
      (Polynomial.X : ℚ[X]) = 0 at bad
    rw [Derivation.commutator_apply] at bad
    change derivative (Polynomial.X * derivative (Polynomial.X : ℚ[X])) -
      Polynomial.X * derivative (derivative (Polynomial.X : ℚ[X])) = 0 at bad
    simp only [derivative_X, mul_one, derivative_one, mul_zero, sub_zero] at bad
    exact one_ne_zero bad

end LieRinehartMorphismPresheafTest
