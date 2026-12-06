/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Algebra.Prod
import Mathlib.CategoryTheory.ComposableArrows.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Fin
import MathlibExt.RingTheory.Ideal.Quotient.ReducedAlgebraFilteredColimit

/-!
# Consumer tests for filtered colimits and reduction

A two-stage diagram discards the second factor and augments the dual-number factor.
A power that is nonzero at the first stage vanishes after the transition. The reduction
comparison and its inverse read the surviving integer scalar on each side.
-/

noncomputable section

open CategoryTheory Limits CommAlgCat

private abbrev D := DualNumber ℤ
private abbrev Source := CommAlgCat.of ℤ (D × ℤ)
private abbrev Target := CommAlgCat.of ℤ ℤ
private abbrev Red := reductionFunctor ℤ

private def transition : Source ⟶ Target := ofHom
  ((TrivSqZeroExt.fstHom ℤ ℤ ℤ).comp (AlgHom.fst ℤ D ℤ))

private abbrev F : Fin 2 ⥤ CommAlgCat ℤ := ComposableArrows.mk₁ transition
private abbrev eps : D := DualNumber.eps
private def killed : F.obj 0 := (eps, 1)
private def retained : F.obj 0 := ((2 + eps), 7)
private def killedTransition : (0 : Fin 2) ⟶ (1 : Fin 2) := homOfLE (by decide)

example : killed ^ 2 ≠ 0 := by
  intro h
  have h' := congrArg Prod.snd h
  change (1 : ℤ) = 0 at h'
  exact one_ne_zero h'

example : (colimit.ι F 0 killed) ^ 2 = 0 :=
  (filteredColimit_ι_pow_eq_zero_iff F 0 killed 2).2 ⟨1, killedTransition, rfl⟩

example : IsReduced (colimit (F ⋙ Red) : CommAlgCat ℤ) :=
  isReduced_filteredColimit (F ⋙ Red) (fun j ↦ isReduced_reduction (F.obj j))

private def originalObs : Red.obj (colimit F) ⟶ Target :=
  reductionLift (colimit.desc F (coconeOfDiagramTerminal (Fin.isTerminalLast 1) F))

private def reducedObs : colimit (F ⋙ Red) ⟶ Target :=
  colimit.desc (F ⋙ Red) (coconeOfDiagramTerminal (Fin.isTerminalLast 1) (F ⋙ Red)) ≫
    reductionLift (𝟙 Target)

private theorem originalObs_retained :
    originalObs (Ideal.Quotient.mk (nilradical (colimit F : CommAlgCat ℤ))
      (colimit.ι F 0 retained)) = 2 := by
  change (colimit.desc F (coconeOfDiagramTerminal (Fin.isTerminalLast 1) F))
    (colimit.ι F 0 retained) = 2
  rw [← CommAlgCat.comp_apply, colimit.ι_desc]
  rfl

private theorem reducedObs_retained :
    reducedObs (colimit.ι (F ⋙ Red) 0 (Ideal.Quotient.mk (nilradical Source) retained)) = 2 := by
  change (colimit.ι (F ⋙ Red) 0 ≫
    colimit.desc (F ⋙ Red) (coconeOfDiagramTerminal (Fin.isTerminalLast 1) (F ⋙ Red)) ≫
    reductionLift (𝟙 Target)) (Ideal.Quotient.mk (nilradical Source) retained) = 2
  rw [← Category.assoc, colimit.ι_desc]
  rfl

example : reducedObs ((reductionFilteredColimitIso F).hom
      (Ideal.Quotient.mk (nilradical (colimit F : CommAlgCat ℤ))
        (colimit.ι F 0 retained))) = 2 := by
  rw [reductionFilteredColimitIso_hom_mk]
  exact reducedObs_retained

example : originalObs ((reductionFilteredColimitIso F).inv
      (colimit.ι (F ⋙ Red) 0 (Ideal.Quotient.mk (nilradical Source) retained))) = 2 := by
  have h := reductionFilteredColimitIso_inv_mk F 0 retained
  exact (congrArg (fun x : Red.obj (colimit F) ↦ originalObs x) h).trans originalObs_retained

example : reducedObs ((reductionFilteredColimitIso F).hom
    (Ideal.Quotient.mk (nilradical (colimit F : CommAlgCat ℤ)) (colimit.ι F 0 killed))) = 0 := by
  rw [reductionFilteredColimitIso_hom_mk]
  change (colimit.ι (F ⋙ Red) 0 ≫
    colimit.desc (F ⋙ Red) (coconeOfDiagramTerminal (Fin.isTerminalLast 1) (F ⋙ Red)) ≫
    reductionLift (𝟙 Target)) (Ideal.Quotient.mk (nilradical Source) killed) = 0
  rw [← Category.assoc, colimit.ι_desc]
  rfl
