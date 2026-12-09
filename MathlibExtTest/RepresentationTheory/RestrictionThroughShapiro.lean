/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RepresentationTheory.RestrictionThroughShapiro
import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteIndexCorestriction

open CategoryTheory MathlibExt.RepresentationTheory.RestrictionThroughShapiroWanted

namespace MathlibExtTest.RepresentationTheory.RestrictionThroughShapiro

universe u

/-- Restriction is natural in the representation: restricting along `H ≤ G` and then mapping
by `f` is the same as mapping by `f` and then restricting. -/
theorem map_subtype_naturality {k G : Type u} [CommRing k] [Group G] (H : Subgroup G)
    {A B : Rep.{u} k G} (f : A ⟶ B) (n : ℕ) :
    groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype A)) n ≫
        groupCohomology.map (MonoidHom.id H) ((Rep.resFunctor H.subtype).map f) n =
      groupCohomology.map (MonoidHom.id G) f n ≫
        groupCohomology.map H.subtype (𝟙 (Rep.res H.subtype B)) n := by
  have hA := map_subtype_eq_map_unit_comp_coindIso H A n
  have hB := map_subtype_eq_map_unit_comp_coindIso H B n
  have hnat :
      groupCohomology.map (MonoidHom.id G)
          (Rep.coindMap H.subtype ((Rep.resFunctor H.subtype).map f)) n ≫
          (groupCohomology.coindIso (Rep.res H.subtype B) n).hom =
        (groupCohomology.coindIso (Rep.res H.subtype A) n).hom ≫
          groupCohomology.map (MonoidHom.id H) ((Rep.resFunctor H.subtype).map f) n :=
    groupCohomology.coindIso_hom_naturality _ n
  have hunit := NatTrans.naturality ((Rep.resCoindAdjunction k H.subtype).unit) f
  simp only [Functor.id_map, Functor.comp_map, Rep.coindFunctor_map] at hunit
  rw [hA, hB, Category.assoc, ← hnat, ← groupCohomology.map_id_comp_assoc, ← hunit,
    groupCohomology.map_id_comp_assoc]

/-! ## Restriction on `C₄` with its even-exponent subgroup -/

/-- The cyclic group of order four, written multiplicatively. -/
abbrev C4 := Multiplicative (ZMod 4)

/-- The subgroup `{1, r²}` of `C4`: the even exponents. -/
def evenSub : Subgroup C4 where
  carrier := {x | (Multiplicative.toAdd x).val % 2 = 0}
  mul_mem' := by decide
  one_mem' := by decide
  inv_mem' := by decide

/-- The trivial representation of `C4` on `ZMod 2`. -/
noncomputable abbrev A2 : Rep (ZMod 2) C4 := Rep.trivial (ZMod 2) C4 (ZMod 2)

/-- The restriction of the trivial representation `A2` to `evenSub` is trivial. -/
private instance resIsTrivial : (Rep.res evenSub.subtype A2).IsTrivial where
  out h := Representation.isTrivial_def A2.ρ (evenSub.subtype h)

/-- The class of `1` in `H⁰(C4, A2)`. -/
private noncomputable def x₀ : groupCohomology A2 0 :=
  (groupCohomology.H0IsoOfIsTrivial A2).inv 1

/-- The class of `1` in `H⁰(evenSub, Res A2)`. -/
private noncomputable def expected : groupCohomology (Rep.res evenSub.subtype A2) 0 :=
  (groupCohomology.H0IsoOfIsTrivial (Rep.res evenSub.subtype A2)).inv 1

/-- The element `1` is an invariant of `A2`. -/
private theorem h1memA : (1 : ZMod 2) ∈ A2.ρ.invariants := by
  simp [Representation.isTrivial_apply]

/-- `x₀` maps to `1` under the identification `H⁰(C4, A2) ≅ ZMod 2`. -/
private theorem hx₀ : (groupCohomology.H0IsoOfIsTrivial A2).hom x₀ = 1 := by
  rw [show x₀ = (groupCohomology.H0IsoOfIsTrivial A2).inv 1 from rfl,
    ← CategoryTheory.comp_apply, Iso.inv_hom_id, CategoryTheory.id_apply]

/-- `expected` maps to `1` under the identification `H⁰(evenSub, Res A2) ≅ ZMod 2`. -/
private theorem hexp : (groupCohomology.H0IsoOfIsTrivial
    (Rep.res evenSub.subtype A2)).hom expected = 1 := by
  rw [show expected =
      (groupCohomology.H0IsoOfIsTrivial (Rep.res evenSub.subtype A2)).inv 1 from rfl,
    ← CategoryTheory.comp_apply, Iso.inv_hom_id, CategoryTheory.id_apply]

/-- `x₀` is the class of the invariant `1`. -/
private theorem hH0x₀ : (groupCohomology.H0Iso A2).hom x₀ = ⟨1, h1memA⟩ := by
  have hx : x₀ = (groupCohomology.H0Iso A2).inv ⟨1, h1memA⟩ := rfl
  rw [hx, ← CategoryTheory.comp_apply, Iso.inv_hom_id, CategoryTheory.id_apply]

/-- The counit `x ↦ x(1)` after the unit `a ↦ (g ↦ g • a)` sends `1` to `1`. -/
private theorem hcounit_unit :
    (((Rep.resCoindAdjunction (ZMod 2) evenSub.subtype).counit.app
      (Rep.res evenSub.subtype A2)).hom
      ((((Rep.resCoindAdjunction (ZMod 2) evenSub.subtype).unit.app A2).hom
        (1 : ZMod 2)))) = (1 : ZMod 2) := rfl

/-- Restriction along `evenSub` sends the class of `1` to the class of `1`: in degree zero
it is the inclusion of invariants (`groupCohomology.map_H0Iso_hom_f`). -/
private theorem res_apply :
    (groupCohomology.map evenSub.subtype (𝟙 (Rep.res evenSub.subtype A2)) 0).hom x₀ =
      expected := by
  have h := groupCohomology.map_H0Iso_hom_f_apply (f := evenSub.subtype)
    (φ := 𝟙 (Rep.res evenSub.subtype A2)) (x := x₀)
  have key : (groupCohomology.H0IsoOfIsTrivial (Rep.res evenSub.subtype A2)).hom
      ((groupCohomology.map evenSub.subtype (𝟙 (Rep.res evenSub.subtype A2)) 0).hom x₀) =
      (groupCohomology.H0IsoOfIsTrivial (Rep.res evenSub.subtype A2)).hom expected := by
    rw [hexp]
    change ((groupCohomology.shortComplexH0 (Rep.res evenSub.subtype A2)).f.hom
      ((groupCohomology.H0Iso (Rep.res evenSub.subtype A2)).hom
        ((groupCohomology.map evenSub.subtype (𝟙 (Rep.res evenSub.subtype A2)) 0).hom
          x₀))) = (1 : ZMod 2)
    rw [h]
    have h1 : ((groupCohomology.shortComplexH0 A2).f.hom
      ((groupCohomology.H0Iso A2).hom x₀)) = (1 : ZMod 2) := hx₀
    rw [h1]
    simp
  have h2 := congrArg
    (groupCohomology.H0IsoOfIsTrivial (Rep.res evenSub.subtype A2)).inv key
  have hinv : ∀ a : groupCohomology (Rep.res evenSub.subtype A2) 0,
      (groupCohomology.H0IsoOfIsTrivial _).inv
        ((groupCohomology.H0IsoOfIsTrivial _).hom a) = a := fun a => by
    rw [← CategoryTheory.comp_apply, Iso.hom_inv_id, CategoryTheory.id_apply]
  rwa [hinv, hinv] at h2

/-- The Shapiro composite sends the class of `1` to the class of `1`: the unit lands in the
invariants (`groupCohomology.map_id_comp_H0Iso_hom`), and Shapiro's isomorphism is the
counit evaluation at `1` (`groupCohomology.coindIso_hom_eq`). -/
private theorem rhs_apply :
    ((groupCohomology.map (MonoidHom.id C4)
      ((Rep.resCoindAdjunction (ZMod 2) evenSub.subtype).unit.app A2) 0) ≫
      (groupCohomology.coindIso (Rep.res evenSub.subtype A2) 0).hom).hom x₀ =
      expected := by
  rw [groupCohomology.coindIso_hom_eq]
  have hA := groupCohomology.map_id_comp_H0Iso_hom_apply
    (A := A2) (B := Rep.coind evenSub.subtype (Rep.res evenSub.subtype A2))
    (f := ((Rep.resCoindAdjunction (ZMod 2) evenSub.subtype).unit.app A2)) (x := x₀)
  have hB := groupCohomology.map_H0Iso_hom_f_apply
    (A := Rep.coind evenSub.subtype (Rep.res evenSub.subtype A2))
    (B := Rep.res evenSub.subtype A2) (f := evenSub.subtype)
    (φ := ((Rep.resCoindAdjunction (ZMod 2) evenSub.subtype).counit.app
      (Rep.res evenSub.subtype A2)))
    (x := (groupCohomology.map (MonoidHom.id C4)
      ((Rep.resCoindAdjunction (ZMod 2) evenSub.subtype).unit.app A2) 0).hom x₀)
  have key : (groupCohomology.H0IsoOfIsTrivial (Rep.res evenSub.subtype A2)).hom
      ((groupCohomology.map (MonoidHom.id C4)
        ((Rep.resCoindAdjunction (ZMod 2) evenSub.subtype).unit.app A2) 0 ≫
        groupCohomology.map evenSub.subtype
          (((Rep.resCoindAdjunction (ZMod 2) evenSub.subtype).counit.app
            (Rep.res evenSub.subtype A2))) 0).hom x₀) = 1 := by
    change ((groupCohomology.shortComplexH0 (Rep.res evenSub.subtype A2)).f.hom
      ((groupCohomology.H0Iso (Rep.res evenSub.subtype A2)).hom
        ((groupCohomology.map evenSub.subtype
          (((Rep.resCoindAdjunction (ZMod 2) evenSub.subtype).counit.app
            (Rep.res evenSub.subtype A2))) 0).hom
          ((groupCohomology.map (MonoidHom.id C4)
            ((Rep.resCoindAdjunction (ZMod 2) evenSub.subtype).unit.app A2) 0).hom
            x₀)))) = (1 : ZMod 2)
    rw [hB, hA, hH0x₀]
    exact hcounit_unit
  have key2 : (groupCohomology.H0IsoOfIsTrivial (Rep.res evenSub.subtype A2)).hom
      ((groupCohomology.map (MonoidHom.id C4)
        ((Rep.resCoindAdjunction (ZMod 2) evenSub.subtype).unit.app A2) 0 ≫
        groupCohomology.map evenSub.subtype
          (((Rep.resCoindAdjunction (ZMod 2) evenSub.subtype).counit.app
            (Rep.res evenSub.subtype A2))) 0).hom x₀) =
      (groupCohomology.H0IsoOfIsTrivial (Rep.res evenSub.subtype A2)).hom
        expected := key.trans hexp.symm
  have h2 := congrArg
    (groupCohomology.H0IsoOfIsTrivial (Rep.res evenSub.subtype A2)).inv key2
  have hinv : ∀ a : groupCohomology (Rep.res evenSub.subtype A2) 0,
      (groupCohomology.H0IsoOfIsTrivial _).inv
        ((groupCohomology.H0IsoOfIsTrivial _).hom a) = a := fun a => by
    rw [← CategoryTheory.comp_apply, Iso.hom_inv_id, CategoryTheory.id_apply]
  rwa [hinv, hinv] at h2

/-- The class of `1` in `H⁰(evenSub, Res A2)` is nonzero. -/
private theorem expected_ne_zero : expected ≠ 0 := by
  intro hcon
  have h0 := congrArg
    (groupCohomology.H0IsoOfIsTrivial (Rep.res evenSub.subtype A2)).hom hcon
  rw [hexp, map_zero] at h0
  exact one_ne_zero h0

/-- The restriction equation on the class of `1 ∈ H⁰(C4, A2)`, by rewriting with
`map_subtype_eq_map_unit_comp_coindIso`. -/
example : (groupCohomology.map evenSub.subtype (𝟙 (Rep.res evenSub.subtype A2)) 0).hom x₀ =
    ((groupCohomology.map (MonoidHom.id C4)
      ((Rep.resCoindAdjunction (ZMod 2) evenSub.subtype).unit.app A2) 0) ≫
      (groupCohomology.coindIso (Rep.res evenSub.subtype A2) 0).hom).hom x₀ := by
  rw [map_subtype_eq_map_unit_comp_coindIso]

/-- Both sides compute to the nonzero class `expected`, independently of the restriction
equation and of `groupCohomology.map_subtype_comp_cor`. -/
example : (groupCohomology.map evenSub.subtype (𝟙 (Rep.res evenSub.subtype A2)) 0).hom x₀ =
    expected ∧
    ((groupCohomology.map (MonoidHom.id C4)
      ((Rep.resCoindAdjunction (ZMod 2) evenSub.subtype).unit.app A2) 0) ≫
      (groupCohomology.coindIso (Rep.res evenSub.subtype A2) 0).hom).hom x₀ =
    expected ∧ expected ≠ 0 :=
  ⟨res_apply, rhs_apply, expected_ne_zero⟩

end MathlibExtTest.RepresentationTheory.RestrictionThroughShapiro
