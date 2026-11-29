/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Author: @toskua, Codex -/
module

import MathlibExt.Algebra.Homology.Embedding.PositiveNatHomology
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.SingleHomology
meta import Mathlib.Tactic.NormNum

/-!
# The degree-zero comparison for a degree-one integer complex

The native positive restriction of the integer module concentrated in degree one has a
nonzero degree-zero class. The chosen comparison sends that class to the original class of
one, and the cycle comparison retains its actual inclusion into the integer term.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace MathlibExtTest.PositiveRestriction
private abbrev C := ModuleCat.{0} ℤ
private abbrev V : C := ModuleCat.of ℤ ℤ
private abbrev K := (HomologicalComplex.single C (.down ℕ) 1).obj V
private abbrev T := K.restriction ChainComplex.kernelTailEmbedding
private lemma outgoing_zero : K.d 1 0 = 0 := by simp [K]
private abbrev eX := HomologicalComplex.singleObjXSelf (.down ℕ) 1 V
private abbrev eH := ChainComplex.positiveRestrictionHomologyIso K outgoing_zero 0
private abbrev hX := HomologicalComplex.singleObjHomologySelfIso (.down ℕ) 1 V
private abbrev cyclePoint : T.cycles 0 := (ChainComplex.cycles₀Iso T).inv.hom (eX.inv.hom (1 : ℤ))
private abbrev classPoint : T.homology 0 := T.homologyπ 0 (cyclePoint)

private lemma comparison_class :
    T.homologyπ 0 ≫ eH.hom ≫ hX.hom = T.iCycles 0 ≫ eX.hom := by
  rw [← Category.assoc]
  rw [← ChainComplex.positiveRestrictionHomologyIso_π K outgoing_zero 0,
    Category.assoc, HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom,
    HomologicalComplex.singleObjCyclesSelfIso_hom, ← Category.assoc,
    ChainComplex.positiveRestrictionCyclesIso_i K outgoing_zero 0]
  rfl

private lemma cycle_value : eX.hom.hom (T.iCycles 0 (cyclePoint)) = (1 : ℤ) := by
  have h := ConcreteCategory.congr_hom (ChainComplex.cycles₀Iso T).inv_hom_id (eX.inv.hom (1 : ℤ))
  change T.iCycles 0 (cyclePoint) = eX.inv.hom (1 : ℤ) at h
  exact (congrArg eX.hom.hom h).trans (ConcreteCategory.congr_hom eX.inv_hom_id (1 : ℤ))

example : eX.hom.hom (T.iCycles 0 (cyclePoint)) = (1 : ℤ) := cycle_value

example : hX.hom.hom (eH.hom.hom classPoint) = (1 : ℤ) := by
  have h := ConcreteCategory.congr_hom comparison_class cyclePoint
  exact h.trans cycle_value

example : classPoint ≠ 0 := by
  intro h
  have hv : hX.hom.hom (eH.hom.hom classPoint) = (1 : ℤ) :=
    (ConcreteCategory.congr_hom comparison_class cyclePoint).trans cycle_value
  have hz := congrArg (fun z => hX.hom.hom (eH.hom.hom z)) h
  have hz0 : hX.hom.hom (eH.hom.hom 0) = 0 :=
    (congrArg hX.hom.hom eH.hom.hom.map_zero).trans hX.hom.hom.map_zero
  exact (by decide : (1 : ℤ) ≠ 0) (hv.symm.trans (hz.trans hz0))

end MathlibExtTest.PositiveRestriction
