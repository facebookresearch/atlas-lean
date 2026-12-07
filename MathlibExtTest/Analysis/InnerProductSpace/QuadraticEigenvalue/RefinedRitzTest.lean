/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.QuadraticEigenvalue.RefinedRitz

/-!
# Refined Ritz projection bound tests

A two-dimensional pencil exercises the estimate at a distinct Ritz value. An exact Ritz vector
in the trial space gives equality and refutes the printed strict inequality.
-/

open ContinuousLinearMap

namespace RefinedRitzTest

local notation "State" n:max => EuclideanSpace ℂ (Fin n)
local notation "Companion" n:max => WithLp 2 (State n × State n)
local notation "Block" n:max => WithLp 2 (ℂ × State (2 * n - 1))

section Nondegenerate

private noncomputable def eigenvector : State 2 := EuclideanSpace.single 0 1
private noncomputable def trialVector : State 2 :=
  WithLp.toLp 2 ![((3 / 5 : ℝ) : ℂ), ((4 / 5 : ℝ) : ℂ)]

private theorem eigenvector_norm : ‖eigenvector‖ = 1 := by simp [eigenvector]

private theorem trialVector_norm : ‖trialVector‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  norm_num [trialVector, Complex.norm_real, Real.norm_eq_abs]

local notation "Mass" => ContinuousLinearMap.id ℂ (State 2)

private noncomputable def stiffness : State 2 →L[ℂ] State 2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 ![0, -(25 / 8 : ℂ) * x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun a x => by ext i; fin_cases i <;> simp [mul_left_comm] }

/-- Put the lower first coordinate before the other three companion coordinates. -/
private noncomputable def coordinates : Block 2 ≃ₗᵢ[ℂ] Companion 2 where
  toFun v := WithLp.toLp 2
    (WithLp.toLp 2 ![v.snd 0, v.snd 1], WithLp.toLp 2 ![v.fst, v.snd 2])
  invFun w := WithLp.toLp 2
    (w.snd 0, WithLp.toLp 2 ![w.fst 0, w.fst 1, w.snd 1])
  map_add' v w := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℂ (State 2) (State 2)).injective
    apply Prod.ext <;> (ext i; fin_cases i <;> rfl)
  map_smul' a v := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℂ (State 2) (State 2)).injective
    apply Prod.ext <;> (ext i; fin_cases i <;> rfl)
  left_inv v := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ (State 3)).injective
    apply Prod.ext
    · rfl
    · ext i; fin_cases i <;> rfl
  right_inv w := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℂ (State 2) (State 2)).injective
    apply Prod.ext <;> (ext i; fin_cases i <;> rfl)
  norm_map' v := by
    let u : State 3 := v.snd
    change ‖(WithLp.toLp 2 (WithLp.toLp 2 ![u 0, u 1],
      WithLp.toLp 2 ![v.fst, u 2]) : Companion 2)‖ = ‖v‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    change _ = ‖v.fst‖ ^ 2 + ‖u‖ ^ 2
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

private noncomputable def upperRow : State 3 →L[ℂ] ℂ := EuclideanSpace.proj 0

private noncomputable def lowerBlock : State 3 →L[ℂ] State 3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => WithLp.toLp 2 ![-u 0, -u 1 + (25 / 8 : ℂ) * u 2, u 1]
      map_add' := fun x y => by
        ext i
        fin_cases i
        all_goals simp
        all_goals ring
      map_smul' := fun a x => by
        ext i
        fin_cases i
        all_goals simp
        ring }

/-- The shifted lower block at the Ritz value 1 on the three remaining coordinates. -/
private noncomputable def shiftedLower : State 3 ≃L[ℂ] State 3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u => WithLp.toLp 2 ![-2 * u 0, -2 * u 1 + (25 / 8 : ℂ) * u 2, u 1 - u 2]
      invFun := fun v => WithLp.toLp 2
        ![-v 0 / 2, (8 / 9 : ℂ) * v 1 + (25 / 9 : ℂ) * v 2,
          (8 / 9 : ℂ) * v 1 + (16 / 9 : ℂ) * v 2]
      map_add' := fun x y => by
        ext i
        fin_cases i
        all_goals simp
        all_goals ring
      map_smul' := fun a x => by
        ext i
        fin_cases i
        all_goals simp
        all_goals ring
      left_inv := fun u => by
        ext i
        fin_cases i
        all_goals simp
        all_goals ring
      right_inv := fun v => by
        ext i
        fin_cases i
        all_goals simp
        all_goals ring }

private theorem shiftedLower_eq :
    shiftedLower.toContinuousLinearMap = lowerBlock - (1 : ℂ) • .id ℂ (State 3) := by
  ext1 u
  simp only [ContinuousLinearEquiv.coe_coe, sub_apply, one_smul, id_apply]
  ext i
  fin_cases i
  · change -2 * u 0 = -u 0 - u 0
    ring
  · change -2 * u 1 + (25 / 8 : ℂ) * u 2 = (-u 1 + (25 / 8 : ℂ) * u 2) - u 1
    ring
  · change u 1 - u 2 = u 1 - u 2
    rfl

private theorem shiftedLower_sep : 0 < ‖shiftedLower.symm.toContinuousLinearMap‖⁻¹ := by
  apply inv_pos.mpr
  apply norm_pos_iff.mpr
  intro h
  let e : State 3 := EuclideanSpace.single 0 1
  have heq := congrArg (fun f : State 3 →L[ℂ] State 3 => f (shiftedLower e)) h
  rw [ContinuousLinearEquiv.coe_coe, shiftedLower.symm_apply_apply, zero_apply] at heq
  simpa [e] using congrArg (fun w : State 3 => w 0) heq

private theorem companion_blocks (a : ℂ) (u : State 3) :
    coordinates.symm (quadraticCompanionA Mass stiffness (coordinates (WithLp.toLp 2 (a, u)))) =
      WithLp.toLp 2 (0 * a + upperRow u, lowerBlock u) ∧
    coordinates.symm (quadraticCompanionB Mass (coordinates (WithLp.toLp 2 (a, u)))) =
      WithLp.toLp 2 (1 * a + (0 : State 3 →L[ℂ] ℂ) u, ContinuousLinearMap.id ℂ (State 3) u) := by
  constructor
  · rw [quadraticCompanionA_apply]
    apply (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ (State 3)).injective
    apply Prod.ext
    · change u 0 = 0 * a + u 0
      simp
    · ext i
      fin_cases i
      · change -u 0 - 0 = -u 0
        simp
      · change -u 1 - (-(25 / 8 : ℂ) * u 2) = -u 1 + (25 / 8 : ℂ) * u 2
        ring
      · rfl
  · simp only [quadraticCompanionB_apply, id_apply, one_mul, zero_apply, add_zero]
    exact coordinates.symm_apply_apply _

private theorem eigenvector_companion :
    quadraticCompanionA Mass stiffness (WithLp.toLp 2 ((0 : ℂ) • eigenvector, eigenvector)) =
      (0 : ℂ) • quadraticCompanionB Mass (WithLp.toLp 2 ((0 : ℂ) • eigenvector, eigenvector)) := by
  rw [quadraticCompanionA_apply]
  have hK : stiffness eigenvector = 0 := by
    ext i
    fin_cases i
    · rfl
    · change -(25 / 8 : ℂ) * eigenvector 1 = 0
      simp [eigenvector]
  simp [hK]

private theorem coordinates_first :
    coordinates (WithLp.toLp 2 (1, 0)) =
      (Real.sqrt (1 + ‖(0 : ℂ)‖ ^ 2) : ℂ)⁻¹ •
        WithLp.toLp 2 ((0 : ℂ) • eigenvector, eigenvector) := by
  simp
  apply (WithLp.prodContinuousLinearEquiv 2 ℂ (State 2) (State 2)).injective
  apply Prod.ext <;> (ext i; fin_cases i <;> simp [coordinates, eigenvector])

private theorem trial_minimizes (y : State 2) (hy : y ∈ ℂ ∙ trialVector) (hn : ‖y‖ = 1) :
    ‖quadraticResidual Mass Mass stiffness 1 trialVector‖ ≤
      ‖quadraticResidual Mass Mass stiffness 1 y‖ := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
  rw [norm_smul, trialVector_norm, mul_one] at hn
  rw [map_smul, norm_smul, hn, one_mul]

private theorem trial_inner :
    inner ℂ eigenvector trialVector = ((3 / 5 : ℝ) : ℂ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [eigenvector, trialVector]

private theorem trial_projection_norm : ‖(ℂ ∙ trialVector).starProjection eigenvector‖ = 3 / 5 := by
  have hinner : inner ℂ trialVector eigenvector = ((3 / 5 : ℝ) : ℂ) := by
    rw [← inner_conj_symm, trial_inner, Complex.conj_ofReal]
  rw [Submodule.starProjection_unit_singleton ℂ trialVector_norm, hinner, norm_smul,
    trialVector_norm, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
  norm_num

private theorem distance_of_trial : ‖trialVector - (ℂ ∙ eigenvector).starProjection trialVector‖ =
    4 / 5 := by
  have hnorm : ‖(ℂ ∙ eigenvector).starProjection trialVector‖ = 3 / 5 := by
    rw [Submodule.starProjection_unit_singleton ℂ eigenvector_norm, trial_inner, norm_smul,
      eigenvector_norm, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have h := Submodule.norm_sq_eq_add_norm_sq_starProjection trialVector (ℂ ∙ eigenvector)
  rw [Submodule.starProjection_orthogonal_val, trialVector_norm, hnorm] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by linarith)

private theorem distance_of_eigenvector :
    ‖eigenvector - (ℂ ∙ trialVector).starProjection eigenvector‖ = 4 / 5 := by
  have h := Submodule.norm_sq_eq_add_norm_sq_starProjection eigenvector (ℂ ∙ trialVector)
  rw [Submodule.starProjection_orthogonal_val, eigenvector_norm, trial_projection_norm] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp (by linarith)

/-- At μ = 1, the residual is orthogonal to the trial line, so this is an exact Ritz value. -/
private theorem ritz_value :
    inner ℂ trialVector (quadraticResidual Mass Mass stiffness 1 trialVector) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, quadraticResidual_apply]
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, one_pow, one_smul, id_apply]
  change (((3 / 5 : ℝ) : ℂ) + ((3 / 5 : ℝ) : ℂ) + 0) * star (((3 / 5 : ℝ) : ℂ)) +
      (((4 / 5 : ℝ) : ℂ) + ((4 / 5 : ℝ) : ℂ) +
        (-(25 / 8 : ℂ) * ((4 / 5 : ℝ) : ℂ))) * star (((4 / 5 : ℝ) : ℂ)) = 0
  simp only [RCLike.star_def, Complex.conj_ofReal]
  norm_num

private noncomputable def bound : ℝ :=
  Real.sqrt (1 + ‖(0 : ℂ)‖ ^ 2) *
    (‖(0 : ℂ) - 1‖ *
        (‖quadraticCompanionB Mass‖ + ‖quadraticCompanionA Mass stiffness -
          (1 : ℂ) • quadraticCompanionB Mass‖) +
      ‖quadraticCompanionA Mass stiffness - (1 : ℂ) • quadraticCompanionB Mass‖ *
        ‖eigenvector - (ℂ ∙ trialVector).starProjection eigenvector‖) /
    (‖(ℂ ∙ trialVector).starProjection eigenvector‖ * ‖shiftedLower.symm.toContinuousLinearMap‖⁻¹)

example :
    ‖trialVector - (ℂ ∙ eigenvector).starProjection trialVector‖ = 4 / 5 ∧
    ‖(0 : ℂ) - 1‖ = 1 ∧
    ‖eigenvector - (ℂ ∙ trialVector).starProjection eigenvector‖ = 4 / 5 ∧
    ‖(ℂ ∙ trialVector).starProjection eigenvector‖ = 3 / 5 ∧
    0 < ‖shiftedLower.symm.toContinuousLinearMap‖⁻¹ ∧
    inner ℂ trialVector (quadraticResidual Mass Mass stiffness 1 trialVector) = 0 ∧
    ‖(quadraticCompanionA Mass stiffness - (1 : ℂ) • quadraticCompanionB Mass)
        (WithLp.toLp 2 ((1 : ℂ) • trialVector, trialVector))‖ =
      ‖quadraticResidual Mass Mass stiffness 1 trialVector‖ ∧
    ‖trialVector - (ℂ ∙ eigenvector).starProjection trialVector‖ ≤ bound ∧ 0 < bound := by
  have hcos : 0 < ‖(ℂ ∙ trialVector).starProjection eigenvector‖ := by
    rw [trial_projection_norm]
    norm_num
  have hbound : ‖trialVector - (ℂ ∙ eigenvector).starProjection trialVector‖ ≤ bound :=
    refined_ritz_projection_bound Mass Mass stiffness (ℂ ∙ trialVector) 0 1 0 1
      eigenvector trialVector coordinates coordinates upperRow 0 lowerBlock (.id ℂ _) shiftedLower
      eigenvector_companion eigenvector_norm coordinates_first
      (fun a u => (companion_blocks a u).1) (fun a u => (companion_blocks a u).2)
      shiftedLower_eq trial_minimizes shiftedLower_sep hcos
  have hpositive : 0 < bound := by
    have hdist : 0 < ‖trialVector - (ℂ ∙ eigenvector).starProjection trialVector‖ := by
      rw [distance_of_trial]
      norm_num
    exact hdist.trans_le hbound
  exact ⟨distance_of_trial, by simp, distance_of_eigenvector, trial_projection_norm,
    shiftedLower_sep, ritz_value, norm_quadraticCompanion_sub_smul_apply Mass Mass stiffness 1 _,
    hbound, hpositive⟩

end Nondegenerate

section Erratum

private noncomputable abbrev singleton : ℂ ≃ₗᵢ[ℂ] State 1 :=
  (OrthonormalBasis.singleton (Fin 1) ℂ).repr

private noncomputable abbrev exactCoordinates : Block 1 ≃ₗᵢ[ℂ] Companion 1 :=
  (LinearIsometryEquiv.withLpProdCongr 2 singleton (.refl ℂ (State 1))).trans
    (LinearIsometryEquiv.withLpProdComm 2 ℂ (State 1) (State 1))

/-- The source's one-dimensional example gives a valid non-strict bound and a false strict bound. -/
example :
    let E := State 1
    let M := ContinuousLinearMap.id ℂ E
    let x := singleton 1
    let S : Submodule ℂ E := ⊤
    let R : E ≃L[ℂ] E := ContinuousLinearEquiv.neg ℂ
    let left := ‖x - (ℂ ∙ x).starProjection x‖
    let right := Real.sqrt (1 + ‖(0 : ℂ)‖ ^ 2) *
      (‖(0 : ℂ) - 0‖ * (‖quadraticCompanionB M‖ +
        ‖quadraticCompanionA M 0 - (0 : ℂ) • quadraticCompanionB M‖) +
        ‖quadraticCompanionA M 0 - (0 : ℂ) • quadraticCompanionB M‖ * ‖x - S.starProjection x‖) /
      (‖S.starProjection x‖ * ‖R.symm.toContinuousLinearMap‖⁻¹)
    left ≤ right ∧ ¬ left < right := by
  intro E M x S R left right
  have hx : ‖x‖ = 1 := by simp [x]
  have hR : 0 < ‖R.symm.toContinuousLinearMap‖⁻¹ := by
    apply inv_pos.mpr
    apply norm_pos_iff.mpr
    intro h
    have heq := congrArg (fun f : E →L[ℂ] E => f x) h
    simp [R, x] at heq
  have heigen :
      quadraticCompanionA M 0 (WithLp.toLp 2 ((0 : ℂ) • x, x)) =
        (0 : ℂ) • quadraticCompanionB M (WithLp.toLp 2 ((0 : ℂ) • x, x)) := by simp
  refine ⟨refined_ritz_projection_bound M M 0 S 0 0 0 1 x x exactCoordinates exactCoordinates
    singleton.symm.toContinuousLinearMap 0 (-M) M R heigen hx ?_ ?_ ?_ ?_ ?_ hR ?_, ?_⟩
  · simp [exactCoordinates, x]
  · intro a u
    simp [quadraticCompanionA_apply, exactCoordinates, M]
    rfl
  · intro a u
    simp [exactCoordinates, M]
    rfl
  · ext1 u
    simp [R]
    rfl
  · intro y _ _
    simp
  · have htop : S.starProjection x = x :=
      Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top
    rw [htop, hx]
    exact zero_lt_one
  · have hline : (ℂ ∙ x).starProjection x = x :=
      Submodule.starProjection_eq_self_iff.mpr (Submodule.mem_span_singleton_self x)
    have htop : S.starProjection x = x :=
      Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top
    simp [left, right, hline, htop]

end Erratum

section Scalar

-- With scalar coefficients `D = 3`, `K = 5`, `M = 2`, the companion operators act by
-- `A (2, 1) = (-11, 2)`, `B (2, 1) = (4, 1)`, and `Q (2) 1 = 19`.
private theorem scalar_companion_values :
    quadraticCompanionA ((3 : ℂ) • ContinuousLinearMap.id ℂ (State 1))
        ((5 : ℂ) • ContinuousLinearMap.id ℂ (State 1))
        (WithLp.toLp 2 (EuclideanSpace.single 0 2, EuclideanSpace.single 0 1))
      = WithLp.toLp 2 (EuclideanSpace.single 0 (-11), EuclideanSpace.single 0 2)
    ∧ quadraticCompanionB ((2 : ℂ) • ContinuousLinearMap.id ℂ (State 1))
        (WithLp.toLp 2 (EuclideanSpace.single 0 2, EuclideanSpace.single 0 1))
      = WithLp.toLp 2 (EuclideanSpace.single 0 4, EuclideanSpace.single 0 1)
    ∧ quadraticResidual ((2 : ℂ) • ContinuousLinearMap.id ℂ (State 1))
        ((3 : ℂ) • ContinuousLinearMap.id ℂ (State 1))
        ((5 : ℂ) • ContinuousLinearMap.id ℂ (State 1)) 2 (EuclideanSpace.single 0 1)
      = EuclideanSpace.single 0 19 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [quadraticCompanionA_apply, quadraticCompanionB_apply, quadraticResidual_apply,
      EuclideanSpace.single, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    ext i <;>
    fin_cases i <;>
    simp <;>
    norm_num

end Scalar

end RefinedRitzTest
