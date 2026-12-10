/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.GroundRestriction.ExtendingGround
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.GroundRestriction.Automorphisms

/-!
# Rigidity over the extending ground ring

The original projection is surjective. Consequently every derivation of the
base over its actual extending ring vanishes, and the actual native framed
endomorphism and automorphism spaces over this ground are rigid. After
restriction to a smaller ring, the image still consists precisely of the
identity endomorphism or automorphism. These statements retain arbitrary
nonsplit framed extensions and do not assume a comparison isomorphism.
-/

@[expose] public noncomputable section

universe uk u uR

open CategoryTheory
open scoped ModuleCat.Algebra CommAlgCat.FramedGroundScalars

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type uk} [CommRing k] {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}

/-- Surjectivity of the actual projection forces every extending-ground derivation to vanish. -/
theorem extendingGroundDerivation_eq_zero (e : FramedSquareZeroExtension S M)
    (d : Derivation ↥e.E ↥e.extendingGroundBase M.carrier) : d = 0 := by
  apply Derivation.ext
  intro s
  obtain ⟨x, hx⟩ := e.proj_surj s
  change d s = 0
  rw [← hx]
  change d (algebraMap ↥e.E ↥e.extendingGroundBase x) = 0
  exact d.map_algebraMap x

/-- Every actual framed endomorphism over the extending ground ring is the identity. -/
theorem overExtendingAlgebra_end_eq_id (e : FramedSquareZeroExtension S M)
    (h : e.overExtendingAlgebra ⟶ e.overExtendingAlgebra) :
    h = 𝟙 e.overExtendingAlgebra := by
  calc
    h = Hom.ofDerivation e.overExtendingAlgebra h.toDerivation :=
      (Hom.ofDerivation_toDerivation h).symm
    _ = Hom.ofDerivation e.overExtendingAlgebra 0 := by
      rw [extendingGroundDerivation_eq_zero]
    _ = 𝟙 e.overExtendingAlgebra := Hom.ofDerivation_zero _

/-- The actual extending-ground endomorphism space is a subsingleton. -/
instance overExtendingAlgebra_end_subsingleton (e : FramedSquareZeroExtension S M) :
    Subsingleton (e.overExtendingAlgebra ⟶ e.overExtendingAlgebra) :=
  ⟨fun h j => (e.overExtendingAlgebra_end_eq_id h).trans
    (e.overExtendingAlgebra_end_eq_id j).symm⟩

/-- Every actual categorical automorphism over the extending ground ring is one. -/
theorem overExtendingAlgebra_aut_eq_one (e : FramedSquareZeroExtension S M)
    (a : CategoryTheory.Aut e.overExtendingAlgebra) : a = 1 := by
  calc
    a = Aut.ofDerivation e.overExtendingAlgebra
        (CommAlgCat.FramedSquareZeroExtension.Aut.toDerivation a) :=
      (Aut.ofDerivation_toDerivation a).symm
    _ = Aut.ofDerivation e.overExtendingAlgebra 0 := by
      rw [extendingGroundDerivation_eq_zero]
    _ = 1 := Aut.ofDerivation_zero _

/-- The actual extending-ground automorphism group is a subsingleton. -/
instance overExtendingAlgebra_aut_subsingleton (e : FramedSquareZeroExtension S M) :
    Subsingleton (CategoryTheory.Aut e.overExtendingAlgebra) :=
  ⟨fun a b => (e.overExtendingAlgebra_aut_eq_one a).trans
    (e.overExtendingAlgebra_aut_eq_one b).symm⟩

variable {R : Type uR} [CommRing R]

/-- Over an arbitrary smaller ground, an actual endomorphism comes from the extending ground
precisely when it is the identity. -/
theorem exists_extendingGround_end_restriction_iff (e : FramedSquareZeroExtension S M)
    (f : R →+* ↥e.E)
    (h : e.overExtendingAlgebra.restrictGround f ⟶ e.overExtendingAlgebra.restrictGround f) :
    (∃ j : e.overExtendingAlgebra ⟶ e.overExtendingAlgebra, j.restrictGround f = h) ↔
      h = 𝟙 (e.overExtendingAlgebra.restrictGround f) := by
  constructor
  · rintro ⟨j, hj⟩
    rw [e.overExtendingAlgebra_end_eq_id j, Hom.restrictGround_id] at hj
    exact hj.symm
  · intro hh
    refine ⟨𝟙 e.overExtendingAlgebra, ?_⟩
    rw [Hom.restrictGround_id]
    exact hh.symm

/-- The actual automorphism image from the extending ground consists only of one. -/
theorem exists_extendingGround_aut_restriction_iff (e : FramedSquareZeroExtension S M)
    [Algebra R ↥e.E] (a : CategoryTheory.Aut
      (e.overExtendingAlgebra.restrictGround (algebraMap R ↥e.E))) :
    (∃ b : CategoryTheory.Aut e.overExtendingAlgebra,
      Aut.restrictGroundMap (R := R) e.overExtendingAlgebra b = a) ↔ a = 1 := by
  constructor
  · rintro ⟨b, hb⟩
    rw [e.overExtendingAlgebra_aut_eq_one b, map_one] at hb
    exact hb.symm
  · intro ha
    refine ⟨1, ?_⟩
    rw [map_one]
    exact ha.symm

/-- A genuine nonidentity smaller-ground endomorphism obstructs fullness of the faithful
extending-ground restriction functor. -/
theorem extendingGroundRestriction_not_full_of_end (e : FramedSquareZeroExtension S M)
    (f : R →+* ↥e.E)
    (h : e.overExtendingAlgebra.restrictGround f ⟶ e.overExtendingAlgebra.restrictGround f)
    (hh : h ≠ 𝟙 (e.overExtendingAlgebra.restrictGround f)) :
    ¬ (restrictGroundFunctor f e.extendingGroundBase M).Full := by
  intro hFull
  letI := hFull
  obtain ⟨j, hj⟩ := (restrictGroundFunctor f e.extendingGroundBase M).map_surjective h
  exact hh ((e.exists_extendingGround_end_restriction_iff f h).mp ⟨j, hj⟩)

end CommAlgCat.FramedSquareZeroExtension
