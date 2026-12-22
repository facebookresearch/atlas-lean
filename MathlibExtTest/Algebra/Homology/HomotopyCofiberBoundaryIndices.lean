/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiberFunctor.ZeroNextTerms
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Data.ZMod.Basic

/-!
# Nonzero cofibers at initial and isolated indices

For the identity arrow on ZMod 4 concentrated at an initial or isolated
index, the native cofiber retains the target term. Its homology at that
index is therefore ZMod 4. A strict square that doubles both complexes
acts on the actual cofiber homology by 1 → 2, even though the shape has no
predecessor there. This nonzero homology also obstructs contracting the
identity of the cofiber. The construction applies the public arrow
functor and its target inclusion, rather than assuming a contraction.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open HomologicalComplex
open HomologicalComplex.homotopyCofiber

universe w

namespace HomotopyCofiberBoundaryIndices

abbrev R := ZMod 4
abbrev A : ModuleCat R := ModuleCat.of R R

def twice : A ⟶ A := ModuleCat.ofHom ((2 : R) • LinearMap.id)

theorem twice_square : twice ≫ twice = 0 := by
  apply ModuleCat.hom_ext
  ext x
  change (2 : R) • ((2 : R) • x) = 0
  rw [smul_smul, show (2 : R) * 2 = 0 by decide, zero_smul]

namespace SingleFixture

variable {ι : Type w} [DecidableEq ι] (c : ComplexShape ι) [DecidableRel c.Rel] (j : ι)

abbrev singleFunctor := HomologicalComplex.single (ModuleCat R) c j
abbrev X := (singleFunctor c j).obj A
abbrev K := homotopyCofiber (𝟙 (X c j))
abbrev scalar : X c j ⟶ X c j := (singleFunctor c j).map twice

def square : Arrow.mk (𝟙 (X c j)) ⟶ Arrow.mk (𝟙 (X c j)) where
  left := scalar c j
  right := scalar c j
  w := by simp

/-- The actual public arbitrary-shape arrow functor applied to the square. -/
def mapped : K c j ⟶ K c j :=
  (homotopyCofiberFunctorAnyShape (C := ModuleCat R) (c := c)).map (square c j)

variable (hNext : SourceNextZero (X c j))

abbrev targetIso : X c j ≅ K c j := targetIsoOfSourceNextZero (𝟙 (X c j)) hNext

/-- A native homology chart for the actual cofiber, earned from its target inclusion. -/
def detectorIso : (K c j).homology j ≅ A :=
  (HomologicalComplex.homologyFunctor (ModuleCat R) c j).mapIso
      (targetIso c j hNext).symm ≪≫
    HomologicalComplex.singleObjHomologySelfIso c j A

def classOne : (K c j).homology j := (detectorIso c j hNext).inv (1 : R)

theorem classOne_readout : (detectorIso c j hNext).hom (classOne c j hNext) = (1 : R) := by
  have h := congrArg (fun z : A ⟶ A => z (1 : R)) (detectorIso c j hNext).inv_hom_id
  simpa [classOne] using h

/-- The mapped strict square doubles through the actual native homology chart. -/
theorem detector_mapped :
    (detectorIso c j hNext).inv ≫ HomologicalComplex.homologyMap (mapped c j) j ≫
      (detectorIso c j hNext).hom = twice := by
  have hn : (targetIso c j hNext).hom ≫ mapped c j =
      scalar c j ≫ (targetIso c j hNext).hom := by
    simpa only [targetIso, targetIsoOfSourceNextZero_hom, mapped,
      homotopyCofiberFunctorAnyShape_map, square] using
      inr_mapArrowHomAnyShape (square c j)
  have hc : (targetIso c j hNext).hom ≫ mapped c j ≫
      (targetIso c j hNext).inv = scalar c j := by
    rw [← Category.assoc, hn, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  change (HomologicalComplex.singleObjHomologySelfIso c j A).inv ≫
    HomologicalComplex.homologyMap (targetIso c j hNext).hom j ≫
    HomologicalComplex.homologyMap (mapped c j) j ≫
    HomologicalComplex.homologyMap (targetIso c j hNext).inv j ≫
    (HomologicalComplex.singleObjHomologySelfIso c j A).hom = twice
  calc
    _ = (HomologicalComplex.singleObjHomologySelfIso c j A).inv ≫
        HomologicalComplex.homologyMap
          ((targetIso c j hNext).hom ≫ mapped c j ≫ (targetIso c j hNext).inv) j ≫
        (HomologicalComplex.singleObjHomologySelfIso c j A).hom := by
          simp only [HomologicalComplex.homologyMap_comp, Category.assoc]
    _ = (HomologicalComplex.singleObjHomologySelfIso c j A).inv ≫
        HomologicalComplex.homologyMap (scalar c j) j ≫
        (HomologicalComplex.singleObjHomologySelfIso c j A).hom := by rw [hc]
    _ = twice := by
      rw [HomologicalComplex.singleObjHomologySelfIso_hom_naturality]
      simp

theorem mapped_classOne_readout :
    (detectorIso c j hNext).hom
      (HomologicalComplex.homologyMap (mapped c j) j (classOne c j hNext)) = (2 : R) := by
  have h := congrArg (fun z : A ⟶ A => z (1 : R)) (detector_mapped c j hNext)
  simpa [classOne, twice] using h

theorem classOne_ne_zero : classOne c j hNext ≠ 0 := by
  intro hz
  have h := classOne_readout c j hNext
  rw [hz] at h
  have h10 : (1 : R) = 0 := h.symm.trans (by simp)
  exact (by decide : (1 : R) ≠ 0) h10

theorem mapped_classOne_ne_zero :
    HomologicalComplex.homologyMap (mapped c j) j (classOne c j hNext) ≠ 0 := by
  intro hz
  have h := mapped_classOne_readout c j hNext
  rw [hz] at h
  have h20 : (2 : R) = 0 := h.symm.trans (by simp)
  exact (by decide : (2 : R) ≠ 0) h20

/-- Nonzero native homology forbids contracting the cofiber identity. -/
theorem cofiber_not_contractible : ¬ Nonempty (Homotopy (𝟙 (K c j)) 0) := by
  rintro ⟨h⟩
  have hm : (𝟙 ((K c j).homology j)) = 0 := by
    simpa only [HomologicalComplex.homologyMap_id,
      HomologicalComplex.homologyMap_zero] using h.homologyMap_eq j
  have hz : classOne c j hNext = 0 := by
    have hv := congrArg
      (fun z : (K c j).homology j ⟶ (K c j).homology j => z (classOne c j hNext)) hm
    simpa using hv
  exact classOne_ne_zero c j hNext hz

/-- Composing the nonidentity square with itself gives the actual zero map
under the additive cofiber functor. -/
theorem mapped_square : mapped c j ≫ mapped c j = 0 := by
  have hs : scalar c j ≫ scalar c j = 0 := by
    simpa only [scalar, ← Functor.map_comp, twice_square, Functor.map_zero]
  have ha : square c j ≫ square c j = 0 := by
    ext <;> simp [square, hs]
  have h := congrArg
    (fun a => (homotopyCofiberFunctorAnyShape (C := ModuleCat R) (c := c)).map a) ha
  simpa only [Functor.map_comp, Functor.map_zero, mapped] using h

end SingleFixture

/-- The actual nonnegative cochain shape has no predecessor at zero. -/
example : ¬ ∃ n : ℕ, (ComplexShape.up ℕ).Rel n 0 := by
  rintro ⟨n, hn⟩
  exact Nat.succ_ne_zero n hn

def initialNextZero : SourceNextZero (SingleFixture.X (ComplexShape.up ℕ) 0) := by
  intro i j hij
  change i + 1 = j at hij
  have hj : j ≠ 0 := by
    rw [← hij]
    exact Nat.succ_ne_zero i
  exact HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℕ) 0 A j hj

example : (SingleFixture.detectorIso (ComplexShape.up ℕ) 0 initialNextZero).hom
    (HomologicalComplex.homologyMap (SingleFixture.mapped (ComplexShape.up ℕ) 0) 0
      (SingleFixture.classOne (ComplexShape.up ℕ) 0 initialNextZero)) = (2 : R) :=
  SingleFixture.mapped_classOne_readout (ComplexShape.up ℕ) 0 initialNextZero

example : ¬ Nonempty (Homotopy (𝟙 (SingleFixture.K (ComplexShape.up ℕ) 0)) 0) :=
  SingleFixture.cofiber_not_contractible (ComplexShape.up ℕ) 0 initialNextZero

example : SingleFixture.mapped (ComplexShape.up ℕ) 0 ≫
    SingleFixture.mapped (ComplexShape.up ℕ) 0 = 0 :=
  SingleFixture.mapped_square (ComplexShape.up ℕ) 0

def isolatedShape : ComplexShape Unit where
  Rel _ _ := False
  next_eq h _ := False.elim h
  prev_eq h _ := False.elim h

instance : DecidableRel isolatedShape.Rel := fun _ _ => isFalse id

def isolatedNextZero : SourceNextZero (SingleFixture.X isolatedShape ()) := by
  intro i j hij
  exact False.elim hij

example : (SingleFixture.detectorIso isolatedShape () isolatedNextZero).hom
    (HomologicalComplex.homologyMap (SingleFixture.mapped isolatedShape ()) ()
      (SingleFixture.classOne isolatedShape () isolatedNextZero)) = (2 : R) :=
  SingleFixture.mapped_classOne_readout isolatedShape () isolatedNextZero

example : ¬ Nonempty (Homotopy (𝟙 (SingleFixture.K isolatedShape ())) 0) :=
  SingleFixture.cofiber_not_contractible isolatedShape () isolatedNextZero

example : SingleFixture.mapped isolatedShape () ≫ SingleFixture.mapped isolatedShape () = 0 :=
  SingleFixture.mapped_square isolatedShape ()

end HomotopyCofiberBoundaryIndices
