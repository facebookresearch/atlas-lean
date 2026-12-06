/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.ShapeAffineLineNonrepresentable

/-!
# Tests for nonrepresentability of the shaped real affine line

A projection from `ℝ[X] × ℝ[ε]` descends through the actual source quotient. Pulling back
polynomial evaluation along that descent and the quotient gives two distinct sections at
`ℝ[ε]`. Reading the coefficient at `(X, ε)` yields `0` and `1`, while the actual shape unit
identifies the sections.
-/

noncomputable section

open CategoryTheory Opposite CommAlgCat SyntheticDifferentialGeometry.Affine

private abbrev Line := CommAlgCat.of ℝ (Polynomial ℝ)
private abbrev Dual := CommAlgCat.of ℝ (DualNumber ℝ)
private abbrev Source := CommAlgCat.of ℝ (Polynomial ℝ × DualNumber ℝ)
private abbrev Stage : Locusᵒᵖ := op (op Dual)
private abbrev SourcePresheaf : Presheaf.{1} := uliftYoneda.{1}.obj (op Source)

private def projection : Source ⟶ Line :=
  CommAlgCat.ofHom (AlgHom.fst ℝ (Polynomial ℝ) (DualNumber ℝ))

private def marker : Source := (Polynomial.X, DualNumber.eps)

private def atDual (z : DualNumber ℝ) : SourcePresheaf.obj Stage :=
  ULift.up (((reductionUnit ℝ).app Source ≫ reductionLift projection) ≫
    (CommAlgCat.ofHom (Polynomial.aeval z) : Line ⟶ Dual)).op

private theorem coefficient_atDual (z : DualNumber ℝ) :
    TrivSqZeroExt.snd ((atDual z).down.unop marker) = z.snd := by
  unfold atDual
  rw [reductionUnit_comp_lift]
  change (Polynomial.aeval z Polynomial.X).snd = z.snd
  rw [Polynomial.aeval_X]

example : TrivSqZeroExt.snd ((atDual 0).down.unop marker) = 0 ∧
    TrivSqZeroExt.snd ((atDual DualNumber.eps).down.unop marker) = 1 :=
  ⟨coefficient_atDual _, coefficient_atDual _⟩

example : atDual 0 ≠ atDual DualNumber.eps := by
  intro heq
  have h := congrArg (fun x : SourcePresheaf.obj Stage ↦ x.down.unop marker |>.snd) heq
  rw [coefficient_atDual, coefficient_atDual] at h
  exact zero_ne_one h

example : (shapeUnit.app SourcePresheaf).app Stage (atDual 0) =
    (shapeUnit.app SourcePresheaf).app Stage (atDual DualNumber.eps) := by
  let q := reductionUnit.{0, 0} ℝ
  let intoReduction (z : DualNumber ℝ) : Line ⟶ (reductionFunctor ℝ).obj Dual :=
    CommAlgCat.ofHom (Polynomial.aeval (q.app Dual z))
  have hnil : q.app Dual (DualNumber.eps : DualNumber ℝ) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr ⟨2, DualNumber.eps_pow_two⟩)
  have heval (z : DualNumber ℝ) :
      (CommAlgCat.ofHom (Polynomial.aeval z) : Line ⟶ Dual) ≫ q.app Dual =
        intoReduction z := by
    apply CommAlgCat.hom_ext
    apply Polynomial.algHom_ext
    change q.app Dual (Polynomial.aeval z Polynomial.X) =
      Polynomial.aeval (q.app Dual z) Polynomial.X
    exact (congrArg (fun x : DualNumber ℝ ↦ q.app Dual x) (Polynomial.aeval_X z)).trans
      (Polynomial.aeval_X (q.app Dual z)).symm
  have hzero : intoReduction 0 = intoReduction DualNumber.eps := by
    unfold intoReduction
    rw [map_zero, hnil]
  apply ULift.ext
  apply Quiver.Hom.unop_inj
  change (((q.app Source ≫ reductionLift projection) ≫
      (CommAlgCat.ofHom (Polynomial.aeval (0 : DualNumber ℝ)) : Line ⟶ Dual)) ≫ q.app Dual) =
    (((q.app Source ≫ reductionLift projection) ≫
      (CommAlgCat.ofHom (Polynomial.aeval (DualNumber.eps : DualNumber ℝ)) : Line ⟶ Dual)) ≫
      q.app Dual)
  simpa only [Category.assoc] using
    congrArg (fun f : Line ⟶ (reductionFunctor ℝ).obj Dual ↦
      (q.app Source ≫ reductionLift projection) ≫ f)
      ((heval 0).trans (hzero.trans (heval DualNumber.eps).symm))

example (Y : Locus) :
    ¬ Nonempty (uliftYoneda.{1}.obj Y ≅
      infinitesimalShape.obj (uliftYoneda.{1}.obj (op Line))) := by
  rintro ⟨iso⟩
  exact not_isRepresentable_shape_affineLine.{1}
    ((Functor.RepresentableBy.equivUliftYonedaIso _ _).symm iso).isRepresentable
