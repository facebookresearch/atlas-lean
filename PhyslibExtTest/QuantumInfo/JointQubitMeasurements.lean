/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.JointQubitMeasurements
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open POVM Complex
noncomputable section
namespace JointQubitExamples

private abbrev V := EuclideanSpace ℝ (Fin 3)
private def x (r : ℝ) : V := WithLp.toLp 2 ![r, 0, 0]
private def y (r : ℝ) : V := WithLp.toLp 2 ![0, r, 0]

private lemma nx (r : ℝ) : ‖x r‖ = |r| := by
  have h : ‖x r‖ ^ 2 = r^2 := by simp [PiLp.norm_sq_eq_of_L2, x, Fin.sum_univ_three]
  nlinarith [sq_abs r, norm_nonneg (x r), abs_nonneg r]
private lemma ny (r : ℝ) : ‖y r‖ = |r| := by
  have h : ‖y r‖ ^ 2 = r^2 := by simp [PiLp.norm_sq_eq_of_L2, y, Fin.sum_univ_three]
  nlinarith [sq_abs r, norm_nonneg (y r), abs_nonneg r]
private lemma lengths (r s : ℝ) :
    ‖x r + y s‖^2 = r^2 + s^2 ∧ ‖x r - y s‖^2 = r^2 + s^2 := by
  simp [PiLp.norm_sq_eq_of_L2, x, y, Fin.sum_univ_three]

-- Orthogonal noisy X and Y at the boundary. The exhibited ++ effect has a nonreal entry;
-- both marginal identities refer to this same measurement.
example : ∃ G : POVM (Bool × Bool) (Fin 2),
    (∀ i, ∑ j, G.mats (i,j) = (unbiasedQubit (x (3/5)) (by rw [nx]; norm_num)).mats i) ∧
    (∀ j, ∑ i, G.mats (i,j) = (unbiasedQubit (y (4/5)) (by rw [ny]; norm_num)).mats j) ∧
    (G.mats (true,true)).mat 0 0 = 1/4 ∧ (G.mats (true,true)).mat 0 1 = ⟨3/20, -1/5⟩ := by
  let a := x (3/5); let b := y (4/5)
  have hx : ‖a‖ ≤ 1 := by rw [nx]; norm_num
  have hy : ‖b‖ ≤ 1 := by rw [ny]; norm_num
  obtain ⟨h₁,h₂⟩ := lengths (3/5) (4/5)
  have hp : ‖a+b‖ = 1 := by change ‖a+b‖^2 = _ at h₁; nlinarith [norm_nonneg (a+b)]
  have hm : ‖a-b‖ = 1 := by change ‖a-b‖^2 = _ at h₂; nlinarith [norm_nonneg (a-b)]
  let G := unbiasedQubitJoint a b hx hy (by rw [hp,hm]; norm_num)
  refine ⟨G.val, G.property.1, G.property.2, ?_, ?_⟩
  · change (⟨(‖a+b‖ / 2 + ((1/2 : ℝ) • (a+b)) 2)/2, 0⟩ : ℂ) = _
    rw [hp]; norm_num [a,b,x,y,Complex.ext_iff]
  · change (⟨((1/2 : ℝ) • (a+b)) 0 / 2, -(((1/2 : ℝ) • (a+b)) 1 / 2)⟩ : ℂ) = _
    norm_num [a,b,x,y,Complex.ext_iff]

-- The sharp X and Y observables do not have a four-outcome joint POVM.
example : ¬∃ G : POVM (Bool × Bool) (Fin 2),
    (∀ i, ∑ j, G.mats (i,j) = (unbiasedQubit (x 1) (by rw [nx]; norm_num)).mats i) ∧
    ∀ j, ∑ i, G.mats (i,j) = (unbiasedQubit (y 1) (by rw [ny]; norm_num)).mats j := by
  intro h
  have le := (unbiasedQubit_joint_iff (x 1) (y 1) (by rw [nx]; norm_num)
    (by rw [ny]; norm_num)).mp h
  obtain ⟨h₁,h₂⟩ := lengths 1 1
  have hp : 1 < ‖x 1 + y 1‖ := by nlinarith [norm_nonneg (x 1 + y 1)]
  have hm : 1 < ‖x 1 - y 1‖ := by nlinarith [norm_nonneg (x 1 - y 1)]
  linarith

end JointQubitExamples
