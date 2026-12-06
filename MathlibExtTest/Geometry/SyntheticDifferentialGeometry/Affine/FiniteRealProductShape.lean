/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.FiniteRealProductShape

/-!
# Tests for the shape unit of a represented real product

At the nonreduced test algebra `ℝ × ℝ[ε]`, two different coordinate idempotents are read
on the forward map and the inverse. The inverse is evaluated on a separately specified
reduced point that exchanges the roles of the two coordinates.
-/

noncomputable section

open CategoryTheory Opposite CommAlgCat SyntheticDifferentialGeometry.Affine

private abbrev TestAlgebra := CommAlgCat.of ℝ (ℝ × DualNumber ℝ)
private abbrev RealPair := CommAlgCat.of ℝ (ℝ × ℝ)
private abbrev Source := CommAlgCat.of ℝ (Fin 2 → ℝ)
private abbrev TestStage : Locusᵒᵖ := op (op TestAlgebra)
private abbrev Reduced := (reductionFunctor ℝ).obj TestAlgebra
private abbrev shapeIso := finiteRealProductShapeUnitIso.{1} (Fin 2)

private def evalAt (i : Fin 2) : (Fin 2 → ℝ) →ₐ[ℝ] ℝ :=
  Pi.evalAlgHom ℝ (fun _ : Fin 2 ↦ ℝ) i

private def ordered : Source ⟶ TestAlgebra := CommAlgCat.ofHom
  ((evalAt 0).prod ((Algebra.ofId ℝ (DualNumber ℝ)).comp (evalAt 1)))

private def body : TestAlgebra ⟶ RealPair := CommAlgCat.ofHom
  ((AlgHom.fst ℝ ℝ (DualNumber ℝ)).prod
    ((TrivSqZeroExt.fstHom ℝ ℝ ℝ).comp (AlgHom.snd ℝ ℝ (DualNumber ℝ))))

private def readForward (i : Fin 2) : ℝ × ℝ :=
  reductionLift body ((shapeIso.hom.app TestStage (ULift.up ordered.op)).down.unop (Pi.single i 1))

example : readForward 0 = (1, 0) ∧ readForward 1 = (0, 1) := by
  have read (i : Fin 2) : readForward i =
      (Pi.single (M := fun _ ↦ ℝ) i 1 0, Pi.single (M := fun _ ↦ ℝ) i 1 1) := by
    unfold readForward
    rw [finiteRealProductShapeUnitIso_hom]
    change reductionLift body
      (Ideal.Quotient.mk (nilradical TestAlgebra) (ordered (Pi.single i 1))) = _
    rw [reductionLift_mk]
    rfl
  simp [read, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide]

private def reversed : Source ⟶ TestAlgebra := CommAlgCat.ofHom
  ((evalAt 1).prod ((Algebra.ofId ℝ (DualNumber ℝ)).comp (evalAt 0)))

private def supplied : Source ⟶ Reduced := CommAlgCat.ofHom
  ((Ideal.Quotient.mkₐ ℝ (nilradical TestAlgebra)).comp reversed.hom)

private def readInverse (i : Fin 2) : ℝ × DualNumber ℝ :=
  (shapeIso.inv.app TestStage (ULift.up supplied.op)).down.unop (Pi.single i 1)

private theorem readInverse_eq (i : Fin 2) : readInverse i = reversed (Pi.single i 1) := by
  let family := finiteRealProductPointEquiv (Fin 2) TestAlgebra reversed
  have h := (finiteRealProductShapeUnitIso_inv_app.{1} (Fin 2) TestAlgebra supplied).2.2
    family.1 family.2 (fun j ↦ by
      change (reductionUnit ℝ).app TestAlgebra
        ((finiteRealProductPointEquiv (Fin 2) TestAlgebra reversed).1 j) = _
      rw [finiteRealProductPointEquiv_apply]
      rfl)
  exact (congrFun h i).symm.trans (finiteRealProductPointEquiv_apply reversed i)

example : readInverse 0 = (0, 1) ∧ readInverse 1 = (1, 0) := by
  rw [readInverse_eq, readInverse_eq]
  simp [reversed, evalAt]

example : readInverse 0 ≠ readInverse 1 := by
  intro h
  have ht (i : Fin 2) : (readInverse i).1 = Pi.single (M := fun _ ↦ ℝ) i 1 1 := by
    rw [readInverse_eq]
    rfl
  have h' := congrArg Prod.fst h
  rw [ht, ht] at h'
  exact zero_ne_one (by simpa only [Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
    Pi.single_eq_same] using h')

example : ¬ IsReduced TestAlgebra := by
  intro h
  let := h
  have hnil : IsNilpotent ((0, DualNumber.eps) : TestAlgebra) :=
    ⟨2, Prod.ext (zero_pow (by decide)) DualNumber.eps_pow_two⟩
  have hz := IsReduced.eq_zero _ hnil
  exact one_ne_zero (congrArg (fun x : TestAlgebra ↦ x.2.snd) hz)

private abbrev emptyProduct := uliftYoneda.{0}.obj (op (CommAlgCat.of ℝ (Fin 0 → ℝ)))

example : IsIso (shapeUnit.{0}.app emptyProduct) := by
  let e := finiteRealProductShapeUnitIso.{0} (Fin 0)
  have h : e.hom = shapeUnit.{0}.app emptyProduct := finiteRealProductShapeUnitIso_hom.{0} _
  exact h ▸ e.isIso_hom
