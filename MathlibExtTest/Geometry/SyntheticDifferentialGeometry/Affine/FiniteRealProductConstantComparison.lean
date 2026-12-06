/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SyntheticDifferentialGeometry.Affine.FiniteRealProductConstantComparison

/-!
# Constant comparison at two nonreduced test algebras

The stage `ℝ × ℝ[ε]` admits a point using different coordinates in its two factors.
At the dual-number stage alone, idempotents are trivial and the comparison is bijective.
-/

noncomputable section

open CategoryTheory Opposite CommAlgCat SyntheticDifferentialGeometry.Affine

private abbrev Source := CommAlgCat.of ℝ (Fin 2 → ℝ)
private abbrev Dual := CommAlgCat.of ℝ (DualNumber ℝ)
private abbrev Disconnected := CommAlgCat.of ℝ (ℝ × DualNumber ℝ)
private abbrev comparison := finiteRealProductConstantComparison.{1} (Fin 2)

private def coordinate (i : Fin 2) : (Fin 2 → ℝ) →ₐ[ℝ] ℝ :=
  Pi.evalAlgHom ℝ (fun _ : Fin 2 ↦ ℝ) i

private def splitPoint : Source ⟶ Disconnected := CommAlgCat.ofHom
  ((coordinate 0).prod ((Algebra.ofId ℝ (DualNumber ℝ)).comp (coordinate 1)))

private def indicator (i : Fin 2) : Fin 2 → ℝ := Pi.single i 1

private theorem split_readback :
    splitPoint (indicator 0) = (1, 0) ∧ splitPoint (indicator 1) = (0, 1) := by
  change (indicator 0 0, algebraMap ℝ (DualNumber ℝ) (indicator 0 1)) = (1, 0) ∧
    (indicator 1 0, algebraMap ℝ (DualNumber ℝ) (indicator 1 1)) = (0, 1)
  simp [indicator]

example : ¬ Function.Surjective (comparison.app (op (op Disconnected))) := by
  intro surjective
  obtain ⟨i, hi⟩ := surjective (ULift.up splitPoint.op)
  have h := congrArg (fun z ↦ z.down.unop (indicator 0)) hi
  change (comparison.app (op (op Disconnected)) (ULift.up i.down)).down.unop (indicator 0) =
    splitPoint (indicator 0) at h
  rw [finiteRealProductConstantComparison_app_apply, split_readback.1] at h
  have h' := congrArg (fun x : Disconnected ↦ (x.1, x.2.fst)) h
  change (indicator 0 i.down, indicator 0 i.down) = ((1, 0) : ℝ × ℝ) at h'
  exact one_ne_zero ((congrArg Prod.fst h').symm.trans (congrArg Prod.snd h'))

private theorem dualIdempotent (e : Dual) (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have hbody : IsIdempotentElem e.fst := he.map (TrivSqZeroExt.fstHom ℝ ℝ ℝ)
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hbody with h₀ | h₁
  · have hu : IsUnit (1 - e) := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (by simp [h₀])
    have hh := (IsIdempotentElem.iff_eq_one_of_isUnit hu).mp he.one_sub
    exact Or.inl (sub_eq_self.mp hh)
  · have hu : IsUnit e := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (h₁ ▸ isUnit_one)
    exact Or.inr ((IsIdempotentElem.iff_eq_one_of_isUnit hu).mp he)

example : Function.Bijective (comparison.app (op (op Dual))) :=
  (finiteRealProductConstantComparison_bijective_iff.{1} (Fin 2) Dual).mpr dualIdempotent

example : (comparison.app (op (op Dual)) (ULift.up (1 : Fin 2))).down.unop (indicator 0) = 0 ∧
    (comparison.app (op (op Dual)) (ULift.up (1 : Fin 2))).down.unop (indicator 1) = 1 := by
  refine ⟨(finiteRealProductConstantComparison_app_apply.{1} _ Dual 1 (indicator 0)).trans ?_,
    (finiteRealProductConstantComparison_app_apply.{1} _ Dual 1 (indicator 1)).trans ?_⟩ <;>
    simp [indicator]

example : ¬ IsReduced Dual := by
  intro h
  let := h
  have hz := IsReduced.eq_zero (DualNumber.eps : Dual) ⟨2, DualNumber.eps_pow_two⟩
  exact one_ne_zero (congrArg TrivSqZeroExt.snd hz)

example : ¬ IsReduced Disconnected := by
  intro h
  let := h
  have hnil : IsNilpotent ((0, DualNumber.eps) : Disconnected) :=
    ⟨2, Prod.ext (zero_pow (by decide)) DualNumber.eps_pow_two⟩
  exact one_ne_zero (congrArg (fun x : Disconnected ↦ x.2.snd) (IsReduced.eq_zero _ hnil))
