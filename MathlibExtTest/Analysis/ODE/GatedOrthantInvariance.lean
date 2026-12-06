/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.GatedOrthantInvariance
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases

/-! # Examples and boundary tests for gated differential equations -/

noncomputable section

open Set Filter MathlibExt.Analysis.ODE
open scoped Topology NNReal

namespace GatedOrthantTest

private abbrev Plane := Fin 2 → ℝ

private def drift (t : ℝ) (x : Plane) (i : Fin 2) : ℝ :=
  if i = 0 then x 1 + Real.sqrt |t| else 0

private def signedOutput : Plane := fun i => if i = 0 then -7 else 3

private theorem drift_lipschitz (t : ℝ) : LipschitzWith 1 (drift t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))).2
  intro i
  by_cases h : i = 0
  · simpa [drift, h] using norm_le_pi_norm (x - y) 1
  · simp [drift, h]

private theorem drift_inward (t : ℝ) (y : Plane) (hy : ∀ j, 0 ≤ y j) (i : Fin 2) :
    0 ≤ drift t y i := by
  by_cases h : i = 0
  · simpa [drift, h] using add_nonneg (hy 1) (Real.sqrt_nonneg _)
  · simp [drift, h]

-- A numerical constant in an exact estimate, valid even outside the orthant.
private theorem coupled_deficit (t : ℝ) (x : Plane) (i : Fin 2) (hi : x i ≤ 0) :
    -gatedField drift id (fun _ => signedOutput) t x i ≤ 8 * ‖x - (fun j => max (x j) 0)‖ := by
  have hs : ‖signedOutput‖ ≤ 7 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 7)).2
    intro j; fin_cases j <;> norm_num [signedOutput, Real.norm_eq_abs]
  have he := neg_gatedField_le_of_inward_of_face_zero (U := fun _ => signedOutput)
    (drift_lipschitz t) LipschitzWith.id (fun y hy j _ => drift_inward t y hy j)
    (fun _ _ _ hj => hj) x i hi
  exact he.trans (mul_le_mul_of_nonneg_right (by simp; linarith) (norm_nonneg _))

-- The second coordinate drives the first; the explicit forcing is not Lipschitz in time at zero.
-- Start on a face and ask about any supplied solution, not a clipped numerical trajectory.
private theorem coupled_forward {a : ℝ} {x : ℝ → Plane}
    (hx : ∀ t ∈ Ici a, HasDerivWithinAt x (gatedField drift id (fun _ => signedOutput) t (x t))
      (Ici a) t) (h₀ : x a 0 = 0) (h₁ : 0 ≤ x a 1) :
    ∀ t ∈ Ici a, a ≤ t → ∀ i, 0 ≤ x t i := by
  have initial : ∀ i, 0 ≤ x a i := by intro i; fin_cases i <;> simp_all
  have forward := gatedField_preserves_nonnegative_of_inward_of_tendsto ordConnected_Ici
    (fun _ _ _ _ _ => ⟨1, fun t _ => drift_lipschitz t⟩)
    (fun t _ y hy i _ => drift_inward t y hy i) LipschitzWith.id (LipschitzWith.const signedOutput)
    (fun y i => by
      simp only [id_eq, Function.update_self]
      exact nhdsWithin_le_nhds)
    hx (mem_Ici.mpr le_rfl) initial
  exact forward

private abbrev Scalar := Unit → ℝ

private theorem scalar_forward {a : ℝ} {x : ℝ → Scalar}
    (hx : ∀ t ∈ Ici a, HasDerivWithinAt x (fun i => x t i * (-7)) (Ici a) t)
    (h₀ : ∀ i, 0 ≤ x a i) : ∀ t ∈ Ici a, a ≤ t → ∀ i, 0 ≤ x t i := by
  have eqn (t : ℝ) (ht : t ∈ Ici a) : HasDerivWithinAt x
      (gatedField (fun _ _ => 0) id (fun _ _ => -7) t (x t)) (Ici a) t := by
    have vel : gatedField (fun _ _ => 0) id (fun _ _ => -7) t (x t) = (fun i => x t i * (-7)) := by
      funext i; simp [gatedField]
    rw [vel]; exact hx t ht
  exact gatedField_preserves_nonnegative_of_inward_of_face_zero ordConnected_Ici
    (fun _ _ _ _ _ => ⟨0, fun _ _ => LipschitzWith.const 0⟩) (fun _ _ _ _ _ _ => le_rfl)
    LipschitzWith.id (LipschitzWith.const _) (fun _ _ _ hi => hi) eqn (mem_Ici.mpr le_rfl) h₀

-- An actual trajectory, with arbitrary initial amplitude and translated starting time.
private theorem exponential_trajectory (a c : ℝ) (hc : 0 ≤ c) :
    ∀ t ∈ Ici a, a ≤ t → ∀ _i : Unit, 0 ≤ c * Real.exp (-7 * (t - a)) := by
  let x : ℝ → Scalar := fun t _ => c * Real.exp (-7 * (t - a))
  have hd (t : ℝ) (_ : t ∈ Ici a) : HasDerivWithinAt x (fun i => x t i * (-7)) (Ici a) t := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    have he := ((((hasDerivAt_id t).sub_const a).const_mul (-7)).exp.const_mul c).hasDerivWithinAt
      (s := Ici a)
    convert he using 1 <;> simp [x, mul_assoc]
  exact scalar_forward hd (by simpa [x] using fun _ : Unit => hc)

private theorem zero_dimension (a b : ℝ) (hab : a ≤ b) : ∀ i : Fin 0, 0 ≤ (0 : Fin 0 → ℝ) i := by
  let x : ℝ → Fin 0 → ℝ := fun _ => 0
  have hd (t : ℝ) (_ : t ∈ Icc a b) : HasDerivWithinAt x
      (gatedField (fun _ _ => 0) id id t (x t)) (Icc a b) t :=
    hasDerivWithinAt_pi.mpr fun i => Fin.elim0 i
  have forward := gatedField_preserves_nonnegative_of_inward_of_face_zero ordConnected_Icc
    (fun _ _ _ _ _ => ⟨0, fun _ _ => LipschitzWith.const 0⟩) (fun _ _ _ _ i => Fin.elim0 i)
    LipschitzWith.id LipschitzWith.id (fun _ _ _ hi => hi) hd (left_mem_Icc.mpr hab)
    (fun i => Fin.elim0 i)
  exact forward b (right_mem_Icc.mpr hab) hab

-- A unit gate (no gating) and a gate taken from the *other* coordinate violate the face law.
private theorem no_gate : ¬ (∀ y : Scalar, (∀ j, 0 ≤ y j) → ∀ i, y i = 0 → (1 : ℝ) = 0) := by
  intro h
  exact one_ne_zero (h 0 (fun _ => le_rfl) () rfl)

private theorem wrong_gate : ¬ (∀ y : Plane, (∀ j, 0 ≤ y j) → y 0 = 0 → y 1 = 0) := by
  intro h
  let y : Plane := fun j => if j = 0 then 0 else 1
  have hy : ∀ j, 0 ≤ y j := by intro j; dsimp [y]; split <;> norm_num
  simpa [y] using h y hy (by simp [y])

-- With both maps the identity the field squares its input, and its positive trajectory has
-- a pole at 1. Apply the invariant on the actual interval, not on all future times.
private theorem reciprocal_trajectory : ∀ t ∈ Iio (1 : ℝ), 0 ≤ t → ∀ _i : Unit, 0 ≤ (1 - t)⁻¹ := by
  let x : ℝ → Scalar := fun t _ => (1 - t)⁻¹
  have hd (t : ℝ) (ht : t ∈ Iio (1 : ℝ)) : HasDerivWithinAt x
      (gatedField (fun _ _ => 0) id id t (x t)) (Iio 1) t := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    have h := (((hasDerivAt_id t).const_sub 1).inv (sub_ne_zero.mpr (ne_of_gt ht))).hasDerivWithinAt
      (s := Iio 1)
    change HasDerivWithinAt (fun s : ℝ => (1 - s)⁻¹) _ _ _
    convert h using 1
    · rfl
    · simp [gatedField, x, pow_two, one_div]
  have forward := gatedField_preserves_nonnegative_of_inward_of_face_zero ordConnected_Iio
    (fun _ _ _ _ _ => ⟨0, fun _ _ => LipschitzWith.const 0⟩) (fun _ _ _ _ _ _ => le_rfl)
    LipschitzWith.id LipschitzWith.id (fun _ _ _ hi => hi) hd (show (0 : ℝ) ∈ Iio 1 by norm_num)
    (by intro i; norm_num [x])
  exact forward

private theorem square_not_globally_lipschitz (L : ℝ≥0) :
    ¬ LipschitzWith L (fun r : ℝ => r * r) := by
  intro h
  have hp : 0 < (L : ℝ) + 1 := by positivity
  have hs := h.dist_le_mul ((L : ℝ) + 1) 0
  simp only [mul_zero, Real.dist_eq, sub_zero, abs_of_pos hp, abs_of_pos (mul_pos hp hp)] at hs
  nlinarith

-- A finite-time pole: every positive level is exceeded somewhere before time 1.
private theorem reciprocal_unbounded (M : ℝ) (hM : 0 < M) :
    ∃ t ∈ Iio (1 : ℝ), 0 ≤ t ∧ M < (1 - t)⁻¹ := by
  have h₁ : 1 ≤ M + 1 := by linarith
  have h₂ : 0 < (M + 1)⁻¹ := inv_pos.mpr (by linarith)
  refine ⟨1 - (M + 1)⁻¹, sub_lt_self _ h₂, sub_nonneg.mpr ((inv_le_one₀ (by linarith)).mpr h₁), ?_⟩
  simp

-- A differentiable path may cross zero with *zero* derivative there. This is not a gated solution.
private theorem flat_crossing : HasDerivAt (fun t : ℝ => -(t ^ 3)) 0 0 ∧
    ∀ t : ℝ, 0 < t → 0 < -((-t) ^ 3) ∧ -(t ^ 3) < 0 := by
  constructor
  · simpa [Pi.neg_def, Pi.pow_def, id_def] using ((hasDerivAt_id (0 : ℝ)).pow 3).neg
  · intro t ht
    constructor
    · rw [show -((-t) ^ 3) = t ^ 3 by ring]; exact pow_pos ht _
    · exact neg_neg_of_pos (pow_pos ht _)

/-! ### Fields that are Lipschitz only on bounded sets -/

-- `x' = x²` coordinatewise is Lipschitz on every ball, though not on the whole plane.
private theorem square_lipschitzOnWith (R : ℝ) :
    ∃ L, LipschitzOnWith L (fun y : Plane => fun i => y i ^ 2) (Metric.closedBall 0 R) := by
  have h : ContDiff ℝ 1 (fun y : Plane => fun i => y i ^ 2) := by fun_prop
  exact LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall 0 R)
    h.locallyLipschitz.locallyLipschitzOn

-- Every solution on `[0, ∞)` that starts in the closed quadrant stays there.
private theorem square_forward {x : ℝ → Plane}
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (fun i => x t i ^ 2) (Ici 0) t)
    (h₀ : ∀ i, 0 ≤ x 0 i) : ∀ t ∈ Ici (0 : ℝ), 0 ≤ t → ∀ i, 0 ≤ x t i :=
  preserves_nonnegative_of_lipschitzOnWith_of_inward (f := fun _ y i => y i ^ 2) ordConnected_Ici
    (fun _ _ _ _ _ R => (square_lipschitzOnWith R).imp fun _ hL _ _ => hL)
    (fun _ _ y _ i _ => sq_nonneg (y i)) hx (mem_Ici.2 le_rfl) h₀

-- The hypotheses can be met: `t ↦ (1 / (2 - t), 0)` solves `x' = x²` on `[0, 1]`.
private theorem pole_solution (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun s : ℝ => (![(2 - s)⁻¹, 0] : Plane))
      (fun i => (![(2 - t)⁻¹, 0] : Plane) i ^ 2) (Icc 0 1) t := by
  have hne : (2 : ℝ) - t ≠ 0 := by linarith [ht.2]
  refine HasDerivAt.hasDerivWithinAt (hasDerivAt_pi.2 fun i => ?_)
  fin_cases i
  · change HasDerivAt (fun s : ℝ => (2 - s)⁻¹) ((2 - t)⁻¹ ^ 2) t
    have h := ((hasDerivAt_id t).const_sub 2).inv hne
    convert h using 1
    · funext s
      simp
    · simp only [id_eq]
      field_simp
  · simpa using hasDerivAt_const t (0 : ℝ)

example : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i, 0 ≤ (![(2 - t)⁻¹, 0] : Plane) i := fun t ht =>
  preserves_nonnegative_of_lipschitzOnWith_of_inward (f := fun _ y i => y i ^ 2) ordConnected_Icc
    (fun _ _ _ _ _ R => (square_lipschitzOnWith R).imp fun _ hL _ _ => hL)
    (fun _ _ y _ i _ => sq_nonneg (y i)) pole_solution (left_mem_Icc.2 zero_le_one)
    (fun i => by fin_cases i <;> norm_num) t ht ht.1

end GatedOrthantTest
