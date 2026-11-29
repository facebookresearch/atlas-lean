/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua -/

module

import MathlibExt.Algebra.Homology.FirstQuadrantLowestRow
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Homology.SingleHomology
meta import Lean.Elab.Tactic.Omega

/-!
# A nonzero integral zero-column edge

The bicomplex is the native single complex in horizontal degree zero on the native
single integral chain in vertical degree zero. Its positive columns vanish by support,
so the second-page concentration hypothesis is earned. Native zero-differential homology
coordinates identify E²(0,0) with ℤ, and the actual edge sends its unit to a nonzero total
homology class. The lowest-row persistence constructor is also instantiated on that class.
-/

noncomputable section

open CategoryTheory Limits

namespace MathlibExtTest.FirstQuadrantZeroColumnEdge

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev c := ComplexShape.down ℕ
private abbrev V : ChainComplex C ℕ := (HomologicalComplex.single C c 0).obj Z
private abbrev K : HomologicalComplex₂ C c c :=
  (HomologicalComplex.single (ChainComplex C ℕ) c 0).obj V
private abbrev W := K.verticalHomologyComplex 0

private lemma w_d (i j : ℕ) : W.d i j = 0 := by
  change HomologicalComplex.homologyMap (K.d i j) 0 = 0
  have h : K.d i j = 0 := rfl
  rw [h, HomologicalComplex.homologyMap_zero]

private def w0 : W.X 0 ≅ Z :=
  HomologicalComplex.homologyMapIso
    (HomologicalComplex.singleObjXSelf c 0 V) 0 ≪≫
      HomologicalComplex.singleObjHomologySelfIso c 0 Z

private def wH0 : W.homology 0 ≅ W.X 0 :=
  (ShortComplex.HomologyData.ofZeros (W.sc 0)
    (by change W.d (c.prev 0) 0 = 0; exact w_d _ _)
    (by change W.d 0 (c.next 0) = 0; exact w_d _ _)).left.homologyIso

private def e2 :
    ((HomologicalComplex₂.horizontalFirstQuadrantSpectralSequence K).page 2).X (0, 0) ≅ Z :=
  HomologicalComplex₂.horizontalSecondPageVerticalHorizontalHomologyIso K 0 0 ≪≫ wH0 ≪≫ w0

private lemma positive_second_page (p q : ℕ) (hp : 1 ≤ p) :
    IsZero (((HomologicalComplex₂.horizontalFirstQuadrantSpectralSequence K).page 2).X (p, q)) := by
  have hK : IsZero (K.X p) :=
    HomologicalComplex.isZero_single_obj_X c 0 V p (by omega)
  have hmid : IsZero ((K.verticalHomologyComplex q).X p) := by
    change IsZero ((HomologicalComplex.homologyFunctor C c q).obj (K.X p))
    exact (HomologicalComplex.homologyFunctor C c q).map_isZero hK
  have hH : IsZero ((K.verticalHomologyComplex q).homology p) := by
    change IsZero ((K.verticalHomologyComplex q).sc p).homology
    exact ShortComplex.isZero_homology_of_isZero_X₂ ((K.verticalHomologyComplex q).sc p) hmid
  exact IsZero.of_iso hH
    (HomologicalComplex₂.horizontalSecondPageVerticalHorizontalHomologyIso K p q)

private def edge :=
  HomologicalComplex₂.horizontalSecondPageZeroColumnTotalHomologyIso K 0 positive_second_page

private def unit2 :
    ↥(((HomologicalComplex₂.horizontalFirstQuadrantSpectralSequence K).page 2).X (0, 0)) :=
  e2.inv.hom (1 : ℤ)

private lemma unit_coordinate : e2.hom.hom unit2 = (1 : ℤ) :=
  ModuleCat.hom_inv_apply e2 (1 : ℤ)

private lemma unit_nonzero : unit2 ≠ 0 := by
  intro h
  have hv := congrArg e2.hom.hom h
  have hn : (1 : ℤ) = 0 := unit_coordinate.symm.trans
    (hv.trans e2.hom.hom.map_zero)
  exact one_ne_zero hn

example : e2.hom.hom unit2 = (1 : ℤ) := unit_coordinate

example : unit2 ≠ 0 := unit_nonzero

example (p q : ℕ) (hp : 1 ≤ p) :
    IsZero (((HomologicalComplex₂.horizontalFirstQuadrantSpectralSequence K).page 2).X (p, q)) :=
  positive_second_page p q hp

example : edge.hom.hom unit2 ≠ 0 := by
  intro h
  have hv := congrArg edge.inv.hom h
  have hc : unit2 = 0 := (ModuleCat.inv_hom_apply edge unit2).symm.trans
    (hv.trans edge.inv.hom.map_zero)
  exact unit_nonzero hc

example : e2.hom.hom (edge.inv.hom (edge.hom.hom unit2)) = (1 : ℤ) := by
  rw [ModuleCat.inv_hom_apply]
  exact unit_coordinate

private def later :=
  HomologicalComplex₂.horizontalLowestRowZeroColumnPageIso K 0 3
    (fun b hb => False.elim (Nat.not_lt_zero b hb))

example : later.hom.hom unit2 ≠ 0 := by
  intro h
  have hv := congrArg later.inv.hom h
  have hc : unit2 = 0 := (ModuleCat.inv_hom_apply later unit2).symm.trans
    (hv.trans later.inv.hom.map_zero)
  exact unit_nonzero hc

example : e2.hom.hom (later.inv.hom (later.hom.hom unit2)) = (1 : ℤ) := by
  rw [ModuleCat.inv_hom_apply]
  exact unit_coordinate

end MathlibExtTest.FirstQuadrantZeroColumnEdge
