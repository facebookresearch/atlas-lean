/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.PartialTotalStep
public import MathlibExt.Algebra.Homology.PartialTotalRow
public import MathlibExt.Algebra.Homology.FirstQuadrantGradedPieceCokernelIso
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Tactic.NormNum

/-!
# Signed column quotients of a concrete two-by-two bicomplex

Both columns are the rational complex `ℚ —id→ ℚ`, and the horizontal map between them is
the identity chain map. Column one occupies cochain degrees `-2,-1`;
its quotient differential is negative identity. The quotient is nonzero in degree `-1`
and zero in degree `0`. The zero-stage native partial-total projection is an isomorphism.
The categorical cokernel projection followed by the column comparison is the original
column projection, with no prescribed-output assumption.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits HomologicalComplex₂
open scoped ZeroObject

namespace FirstQuadrantGradedPieceFocusedClients

private abbrev C := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ

private def verticalObjects : ℕ → C
  | 0 => Q
  | 1 => Q
  | _ + 2 => 0

private def verticalDifferential : (n : ℕ) → verticalObjects (n + 1) ⟶ verticalObjects n
  | 0 => 𝟙 Q
  | _ + 1 => 0

private abbrev vertical : ChainComplex C ℕ :=
  ChainComplex.of verticalObjects verticalDifferential (by
    intro n
    cases n <;> exact zero_comp)

private def horizontalObjects : ℕ → ChainComplex C ℕ
  | 0 => vertical
  | 1 => vertical
  | _ + 2 => 0

private def horizontalDifferential :
    (n : ℕ) → horizontalObjects (n + 1) ⟶ horizontalObjects n
  | 0 => 𝟙 vertical
  | _ + 1 => 0

private abbrev B : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ) :=
  ChainComplex.of horizontalObjects horizontalDifferential (by
    intro n
    cases n <;> exact zero_comp)

private lemma column_one_d : (B.X 1).d 1 0 = 𝟙 Q := by
  change ChainComplex.of.d verticalObjects verticalDifferential 1 0 = 𝟙 Q
  rw [ChainComplex.of_d]
  rfl

private abbrev column := horizontalDirectColumnCochain B 1
private abbrev lowerCoordinate := horizontalDirectColumnCochainXIso B 1 1
private abbrev upperCoordinate := horizontalDirectColumnCochainXIso B 1 0

private lemma column_signed :
    lowerCoordinate.inv ≫ column.d (-2) (-1) ≫ upperCoordinate.hom = -(𝟙 Q) := by
  have h := horizontalDirectColumnCochainXIso_inv_d_hom B 1 0
  rw [column_one_d] at h
  have hε : ComplexShape.ε₂ (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) (1, 1) = (-1 : ℤˣ) := rfl
  rw [hε] at h
  simpa using h

private lemma column_signed_value :
    upperCoordinate.hom.hom
      ((column.d (-2) (-1)).hom (lowerCoordinate.inv.hom (1 : ℚ))) = -1 := by
  have h := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) column_signed
  change upperCoordinate.hom.hom
    ((column.d (-2) (-1)).hom (lowerCoordinate.inv.hom (1 : ℚ))) = (-1 : ℚ) at h
  exact h

example : (B.partialTotalStepCochainShortComplex 0).ShortExact :=
  B.partialTotalStepCochainShortExact 0

example : (B.partialTotalStepCochainShortComplex 1).ShortExact :=
  B.partialTotalStepCochainShortExact 1

example : lowerCoordinate.inv ≫ column.d (-2) (-1) ≫ upperCoordinate.hom = -(𝟙 Q) :=
  column_signed

example : lowerCoordinate.inv ≫ column.d (-2) (-1) ≫ upperCoordinate.hom ≠ 𝟙 Q := by
  intro h
  have hx := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) (column_signed.symm.trans h)
  change (-1 : ℚ) = 1 at hx
  norm_num at hx

private abbrev filtrationMap := horizontalFirstPageFiltrationMap B 1
private abbrev quotient := cokernel filtrationMap
private abbrev κ := horizontalFirstPageCokernelIso B 1
private abbrev κEval (i : ℤ) :=
  (HomologicalComplex.eval C (ComplexShape.up ℤ) i).mapIso κ
private abbrev quotientCoordinate := κEval (-1) ≪≫ upperCoordinate
private def quotientOne : quotient.X (-1) := quotientCoordinate.inv.hom (1 : ℚ)
private def quotientSource : quotient.X (-2) :=
  (κEval (-2)).inv.hom (lowerCoordinate.inv.hom (1 : ℚ))

private lemma quotient_one_coordinate : quotientCoordinate.hom.hom quotientOne = 1 := by
  change (quotientCoordinate.inv ≫ quotientCoordinate.hom).hom (1 : ℚ) = (1 : ℚ)
  rw [quotientCoordinate.inv_hom_id]
  rfl

private lemma quotient_source_map :
    (κ.hom.f (-2)).hom quotientSource = lowerCoordinate.inv.hom (1 : ℚ) := by
  change ((κEval (-2)).inv ≫ (κEval (-2)).hom).hom
    (lowerCoordinate.inv.hom (1 : ℚ)) = _
  rw [(κEval (-2)).inv_hom_id]
  rfl

example : quotientCoordinate.hom.hom quotientOne = (1 : ℚ) := quotient_one_coordinate

example : quotientOne ≠ 0 := by
  intro h
  have hx := congrArg quotientCoordinate.hom.hom h
  have hzero : quotientCoordinate.hom.hom (0 : quotient.X (-1)) = (0 : ℚ) :=
    map_zero quotientCoordinate.hom.hom
  have hbad : (1 : ℚ) = 0 := quotient_one_coordinate.symm.trans (hx.trans hzero)
  exact one_ne_zero hbad

example : IsZero (quotient.X 0) := by
  have hcolumn : IsZero (column.X 0) :=
    horizontalDirectColumnCochain_isZero_X_of_lt B 1 0 (by norm_num)
  exact IsZero.of_iso hcolumn (κEval 0)

example : quotientCoordinate.hom.hom ((quotient.d (-2) (-1)).hom quotientSource) = -1 := by
  have h := congrArg
    (fun f : quotient.X (-2) ⟶ column.X (-1) => f.hom quotientSource)
    (κ.hom.comm (-2) (-1))
  have hx := congrArg upperCoordinate.hom.hom h
  change upperCoordinate.hom.hom
      ((column.d (-2) (-1)).hom ((κ.hom.f (-2)).hom quotientSource)) =
    quotientCoordinate.hom.hom ((quotient.d (-2) (-1)).hom quotientSource) at hx
  rw [quotient_source_map] at hx
  exact hx.symm.trans column_signed_value

example : IsIso (B.partialTotalStepCochainShortComplex 0).g := by
  have h := B.partialTotalStepCochainShortExact 0
  have hf : (B.partialTotalStepCochainShortComplex 0).f = 0 := by
    change (ComplexShape.embeddingDownNat.extendFunctor C).map
      (B.partialTotalStepShortComplex 0).f = 0
    rw [B.partialTotalStepShortComplex_f_zero, Functor.map_zero]
  haveI : Mono (B.partialTotalStepCochainShortComplex 0).g := h.exact.mono_g hf
  haveI : Epi (B.partialTotalStepCochainShortComplex 0).g := h.epi_g
  exact isIso_of_mono_of_epi _

example : cokernel.π filtrationMap ≫ κ.hom =
    horizontalCompleteDirectColumnProjectionMap B 1 := by
  change cokernel.π filtrationMap ≫ horizontalFirstPageCokernelToDirectColumn B 1 = _
  exact cokernel.π_desc _ _ _

end FirstQuadrantGradedPieceFocusedClients
