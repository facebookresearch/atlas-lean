/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.NormNum
import MathlibExt.Analysis.Calculus.ContDiffTaylorAlgebra.Substitution

/-!
# The center in smooth Taylor quotient substitution

For the translation by three, the actual pullback uses the increment at the image point.
Using the uncentered coordinate instead sends the killed cubic to a jet with constant
coefficient twenty-seven. Thus its polynomial evaluation cannot descend.
-/

open scoped ContDiff
open ContDiffTaylor MvPolynomial

noncomputable section

namespace SmoothTaylorNonzeroBodyTest

local notation "E" => EuclideanSpace ℝ (Fin 1)
local notation "S" => smoothFunctions E

private def translate (y : E) : E := WithLp.toLp 2 (fun i ↦ 3 + y i)

private theorem translate_smooth : ContDiff ℝ ∞ translate := by
  apply contDiff_piLp'
  intro i
  exact contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private def pull : S →ₐ[ℝ] S :=
  Subalgebra.functionPrecomp S S translate
    (fun f ↦ (show ContDiff ℝ ∞ f.val from f.property).comp translate_smooth)

private abbrev coordinate : S := increment (0 : E) 0
private abbrev I := idealOfVars (Fin 1) ℝ
private abbrev J := TaylorQuotient 1 2
private abbrev jet := Ideal.Quotient.mkₐ ℝ (I ^ 3)
private abbrev variableJet : J := jet (X 0)
private abbrev uncentered : J := taylorAlgHom (0 : E) 2 (pull coordinate)

private theorem pull_coordinate : pull coordinate = algebraMap ℝ S 3 + coordinate := by
  apply Subtype.ext
  funext y
  change (translate y - 0) 0 = 3 + (y - 0) 0
  rw [sub_zero, sub_zero]
  rfl

/-- The actual pullback subtracts the image point and retains the linear coordinate. -/
example : taylorQuotientPullback translate_smooth (0 : E) 2 variableJet = variableJet := by
  change taylorQuotientPullback translate_smooth (0 : E) 2
    (Ideal.Quotient.mk _ (X 0)) = _
  rw [taylorQuotientPullback_X]
  have h : pull (increment (translate 0) 0) = coordinate := by
    apply Subtype.ext
    funext y
    change (translate y - translate 0) 0 = (y - 0) 0
    rw [PiLp.sub_apply, sub_zero]
    change (3 + y 0) - (3 + (0 : E) 0) = y 0
    simp
  change taylorAlgHom (0 : E) 2 (pull (increment (translate 0) 0)) = _
  rw [h, taylorAlgHom_increment]
  rfl

private def evalOrigin : MvPolynomial (Fin 1) ℝ →ₐ[ℝ] ℝ := aeval (fun _ ↦ (0 : ℝ))

private theorem origin_kills (p : MvPolynomial (Fin 1) ℝ) (hp : p ∈ I ^ 3) :
    evalOrigin p = 0 := by
  have h : I ≤ RingHom.ker evalOrigin.toRingHom := by
    change Ideal.span (Set.range (X (R := ℝ) (σ := Fin 1))) ≤ _
    rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact aeval_X _ i
  have hle : I ^ 3 ≤ I := by
    calc
      I ^ 3 ≤ I ^ 1 := Ideal.pow_le_pow_right (by decide : 1 ≤ 3)
      _ = I := pow_one _
  exact h (hle hp)

private def body : J →ₐ[ℝ] ℝ := Ideal.Quotient.liftₐ (I ^ 3) evalOrigin origin_kills

private theorem body_variable : body variableJet = 0 :=
  (AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp (I ^ 3) evalOrigin origin_kills) (X 0)).trans
    (aeval_X _ 0)

private theorem body_uncentered : body uncentered = 3 := by
  have h : uncentered = algebraMap ℝ J 3 + variableJet := by
    change taylorAlgHom (0 : E) 2 (pull coordinate) = _
    rw [pull_coordinate, map_add, AlgHom.commutes, taylorAlgHom_increment]
    rfl
  rw [h, map_add, body_variable, add_zero, AlgHom.commutes]
  rfl

private abbrev cubic : MvPolynomial (Fin 1) ℝ := X 0 ^ 3
private abbrev rawEval : MvPolynomial (Fin 1) ℝ →ₐ[ℝ] J := aeval (fun _ ↦ uncentered)

private theorem jet_cubic : jet cubic = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow Ideal.mem_span_range_self 3)

private theorem raw_cubic_body : body (rawEval cubic) = 27 := by
  change body (rawEval (X 0 ^ 3)) = _
  rw [map_pow, aeval_X, map_pow, body_uncentered]
  norm_num

/-- The cubic and zero represent the same source jet, but their uncentered evaluations
have different constant coefficients in the target jet. -/
example : jet cubic = jet 0 ∧ body (rawEval cubic) = 27 ∧ body (rawEval 0) = 0 :=
  ⟨jet_cubic.trans (map_zero jet).symm, raw_cubic_body, by rw [map_zero, map_zero]⟩

/-- No algebra map on the truncated quotient can send its variable to the uncentered jet. -/
example : ¬ ∃ f : J →ₐ[ℝ] J, f variableJet = uncentered := by
  rintro ⟨f, hf⟩
  have h : f.comp jet = rawEval := by
    apply MvPolynomial.algHom_ext
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change f variableJet = rawEval (X 0)
    rw [hf, aeval_X]
  have hc : rawEval cubic = 0 := by
    rw [← h, AlgHom.comp_apply, jet_cubic, map_zero]
  have hbody := raw_cubic_body
  rw [hc, map_zero] at hbody
  norm_num at hbody

end SmoothTaylorNonzeroBodyTest
