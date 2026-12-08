/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Physics.Equipartition
import Mathlib.Algebra.Order.Star.Real

/-!
# Tests for equipartition for a quadratic degree of freedom

At unit temperature with unit Boltzmann constant, a quadratic coordinate with energy
`2 * q ^ 2` carries mean energy one half, is Gaussian and independent of a quadratic bath
coordinate. A two-dimensional anisotropic oscillator with cross terms carries mean energy one.
At temperature two with unit Boltzmann constant, the same coordinate carries mean energy one
and the two-dimensional oscillator carries mean energy two.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I,
New Millennium Edition (Basic Books, 2010), §§39-4, 40-6 and 41-1,
https://www.feynmanlectures.caltech.edu/I_39.html,
https://www.feynmanlectures.caltech.edu/I_40.html,
https://www.feynmanlectures.caltech.edu/I_41.html;
R. Fitzpatrick, *Thermodynamics and Statistical Mechanics*, Ch. 7, "Equipartition Theorem",
Eqs. (7.124)–(7.135), https://farside.ph.utexas.edu/teaching/sm1/Thermalhtml/node82.html;
California Institute of Technology, *Physics 127a*, Lecture 7, "Canonical Ensemble – Simple
Examples", Eqs. (2)–(7), http://crossgroup.caltech.edu/Ph127/a/Lecture_7.pdf;
R. C. Tolman, *The Principles of Statistical Mechanics* (Oxford University Press, 1938), §35,
"The general principle of equipartition", Eqs. (35.5)–(35.6), pp. 95–97 (the general principle
`⟨q_i ∂ε/∂q_i⟩ = kT`, which covers energies with cross terms).
-/

open MeasureTheory ProbabilityTheory Real
open scoped Matrix

namespace MathlibExtTest.Physics.Equipartition

private lemma testK_meas : Measurable (fun z : Fin 1 → ℝ => (z 0) ^ 2) :=
  (measurable_pi_apply 0).pow_const 2

private lemma testK_int :
    Integrable (fun z : Fin 1 → ℝ => Real.exp (-1 * (z 0) ^ 2)) := by
  rw [volume_pi]
  have h1 : (fun z : Fin 1 → ℝ => Real.exp (-1 * (z 0) ^ 2))
      = (fun z => ∏ i, Real.exp (-1 * (z i) ^ 2)) := by
    ext z
    exact (Fin.prod_univ_one (fun i => Real.exp (-1 * (z i) ^ 2))).symm
  rw [h1]
  exact Integrable.fintype_prod
    (fun _ => integrable_exp_neg_mul_sq one_pos)

private lemma testK_pos :
    0 < (∫ z : Fin 1 → ℝ, Real.exp (-1 * (z 0) ^ 2)) := by
  have hF : (∫ z : Fin 1 → ℝ, ∏ i, Real.exp (-1 * (z i) ^ 2))
      = ∏ i, ∫ x : ℝ, Real.exp (-1 * x ^ 2) :=
    integral_fintype_prod_volume_eq_prod (fun _ (x : ℝ) => Real.exp (-1 * x ^ 2))
  have heq : (fun z : Fin 1 → ℝ => Real.exp (-1 * (z 0) ^ 2))
      = (fun z => ∏ i, Real.exp (-1 * (z i) ^ 2)) := by
    ext z
    exact (Fin.prod_univ_one (fun i => Real.exp (-1 * (z i) ^ 2))).symm
  have h1 : (∫ z : Fin 1 → ℝ, Real.exp (-1 * (z 0) ^ 2)) = √(π / 1) := by
    rw [heq, hF, Fin.prod_univ_one]
    rw [integral_gaussian]
  rw [h1]
  positivity

private lemma testK_int_half :
    Integrable (fun z : Fin 1 → ℝ => Real.exp (-(1/2 : ℝ) * (z 0) ^ 2)) := by
  rw [volume_pi]
  have h1 : (fun z : Fin 1 → ℝ => Real.exp (-(1/2 : ℝ) * (z 0) ^ 2))
      = (fun z => ∏ i, Real.exp (-(1/2 : ℝ) * (z i) ^ 2)) := by
    ext z
    exact (Fin.prod_univ_one (fun i => Real.exp (-(1/2 : ℝ) * (z i) ^ 2))).symm
  rw [h1]
  exact Integrable.fintype_prod
    (fun _ => integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num))

private lemma testK_pos_half :
    0 < (∫ z : Fin 1 → ℝ, Real.exp (-(1/2 : ℝ) * (z 0) ^ 2)) := by
  have hF : (∫ z : Fin 1 → ℝ, ∏ i, Real.exp (-(1/2 : ℝ) * (z i) ^ 2))
      = ∏ i, ∫ x : ℝ, Real.exp (-(1/2 : ℝ) * x ^ 2) :=
    integral_fintype_prod_volume_eq_prod
      (fun _ (x : ℝ) => Real.exp (-(1/2 : ℝ) * x ^ 2))
  have heq : (fun z : Fin 1 → ℝ => Real.exp (-(1/2 : ℝ) * (z 0) ^ 2))
      = (fun z => ∏ i, Real.exp (-(1/2 : ℝ) * (z i) ^ 2)) := by
    ext z
    exact (Fin.prod_univ_one (fun i => Real.exp (-(1/2 : ℝ) * (z i) ^ 2))).symm
  have h1 : (∫ z : Fin 1 → ℝ, Real.exp (-(1/2 : ℝ) * (z 0) ^ 2))
      = √(π / (1/2 : ℝ)) := by
    rw [heq, hF, Fin.prod_univ_one]
    rw [integral_gaussian]
  rw [h1]
  positivity

private lemma testA_posDef : Matrix.PosDef ((1 : Matrix (Fin 2) (Fin 2) ℝ)
    + Matrix.vecMulVec ![1, 1] ![1, 1]) := by
  apply Matrix.PosDef.add_posSemidef
  · exact Matrix.PosDef.one
  · have h := Matrix.posSemidef_vecMulVec_star_self (![1, 1] : Fin 2 → ℝ)
    simpa using h

example : (∫ x : ℝ × (Fin 1 → ℝ), 2 * x.1 ^ 2
    ∂(volume.tilted (fun x : ℝ × (Fin 1 → ℝ) =>
      -1 * (2 * x.1 ^ 2 + (x.2 0) ^ 2)))) = 1 / 2 := by
  have h := (MathlibExt.Physics.equipartition_quadratic (kB := 1) (T := 1) (β := 1)
    (by norm_num) (by norm_num) (by norm_num) (d := 1)
    (K := fun z : Fin 1 → ℝ => (z 0) ^ 2) testK_meas testK_int testK_pos).1
    2 (by norm_num)
  obtain ⟨-, -, -, -, -, -, hE, -⟩ := h
  have h2 : (1 : ℝ) / (2 * 1) = 1 / 2 := by norm_num
  rw [h2] at hE
  exact hE

example : (∫ x : ℝ × (Fin 1 → ℝ), 2 * x.1 ^ 2
    ∂(volume.tilted (fun x : ℝ × (Fin 1 → ℝ) =>
      -(1/2 : ℝ) * (2 * x.1 ^ 2 + (x.2 0) ^ 2)))) = 1 := by
  have h := (MathlibExt.Physics.equipartition_quadratic (kB := 1) (T := 2) (β := 1/2)
    (by norm_num) (by norm_num) (by norm_num) (d := 1)
    (K := fun z : Fin 1 → ℝ => (z 0) ^ 2) testK_meas testK_int_half testK_pos_half).1
    2 (by norm_num)
  obtain ⟨-, -, -, -, -, -, hE, hEq⟩ := h
  have hEq' : (1 : ℝ) * 2 / 2 = 1 := by norm_num
  rw [hEq, hEq'] at hE
  exact hE

example : HasLaw Prod.fst (gaussianReal 0 ((1 : ℝ) / (2 * 2 * 1)).toNNReal)
      (volume.tilted (fun x : ℝ × (Fin 1 → ℝ) =>
        -1 * (2 * x.1 ^ 2 + (x.2 0) ^ 2)))
    ∧ IndepFun Prod.fst Prod.snd
      (volume.tilted (fun x : ℝ × (Fin 1 → ℝ) =>
        -1 * (2 * x.1 ^ 2 + (x.2 0) ^ 2))) := by
  have h := (MathlibExt.Physics.equipartition_quadratic (kB := 1) (T := 1) (β := 1)
    (by norm_num) (by norm_num) (by norm_num) (d := 1)
    (K := fun z : Fin 1 → ℝ => (z 0) ^ 2) testK_meas testK_int testK_pos).1
    2 (by norm_num)
  obtain ⟨-, -, -, hI, hLaw, -, -, -⟩ := h
  exact ⟨hLaw, hI⟩

example : (∫ x : (Fin 2 → ℝ) × (Fin 1 → ℝ), x.1 ⬝ᵥ (((1 : Matrix (Fin 2) (Fin 2) ℝ)
      + Matrix.vecMulVec ![1, 1] ![1, 1]) *ᵥ x.1)
    ∂(volume.tilted (fun x : (Fin 2 → ℝ) × (Fin 1 → ℝ) =>
      -1 * ((x.1 ⬝ᵥ (((1 : Matrix (Fin 2) (Fin 2) ℝ)
        + Matrix.vecMulVec ![1, 1] ![1, 1]) *ᵥ x.1)) + (x.2 0) ^ 2)))) = 1 := by
  have h := (MathlibExt.Physics.equipartition_quadratic (kB := 1) (T := 1) (β := 1)
    (by norm_num) (by norm_num) (by norm_num) (d := 1)
    (K := fun z : Fin 1 → ℝ => (z 0) ^ 2) testK_meas testK_int testK_pos).2
    2 _ testA_posDef
  obtain ⟨-, -, -, -, hE, hEq⟩ := h
  have h2 : ((2 : ℕ) : ℝ) * 1 * 1 / 2 = 1 := by norm_num
  rw [hEq] at hE
  rw [h2] at hE
  exact hE

example : (∫ x : (Fin 2 → ℝ) × (Fin 1 → ℝ), x.1 ⬝ᵥ (((1 : Matrix (Fin 2) (Fin 2) ℝ)
      + Matrix.vecMulVec ![1, 1] ![1, 1]) *ᵥ x.1)
    ∂(volume.tilted (fun x : (Fin 2 → ℝ) × (Fin 1 → ℝ) =>
      -(1/2 : ℝ) * ((x.1 ⬝ᵥ (((1 : Matrix (Fin 2) (Fin 2) ℝ)
        + Matrix.vecMulVec ![1, 1] ![1, 1]) *ᵥ x.1)) + (x.2 0) ^ 2)))) = 2 := by
  have h := (MathlibExt.Physics.equipartition_quadratic (kB := 1) (T := 2) (β := 1/2)
    (by norm_num) (by norm_num) (by norm_num) (d := 1)
    (K := fun z : Fin 1 → ℝ => (z 0) ^ 2) testK_meas testK_int_half testK_pos_half).2
    2 _ testA_posDef
  obtain ⟨-, -, -, -, hE, hEq⟩ := h
  have hEq' : ((2 : ℕ) : ℝ) * 1 * 2 / 2 = 2 := by norm_num
  rw [hEq, hEq'] at hE
  exact hE

example : IsProbabilityMeasure (volume.tilted (fun x : (Fin 2 → ℝ) × (Fin 1 → ℝ) =>
      -1 * ((x.1 ⬝ᵥ (((1 : Matrix (Fin 2) (Fin 2) ℝ)
        + Matrix.vecMulVec ![1, 1] ![1, 1]) *ᵥ x.1)) + (x.2 0) ^ 2)))
    ∧ Integrable (fun x : (Fin 2 → ℝ) × (Fin 1 → ℝ) =>
      x.1 ⬝ᵥ (((1 : Matrix (Fin 2) (Fin 2) ℝ)
        + Matrix.vecMulVec ![1, 1] ![1, 1]) *ᵥ x.1))
      (volume.tilted (fun x : (Fin 2 → ℝ) × (Fin 1 → ℝ) =>
        -1 * ((x.1 ⬝ᵥ (((1 : Matrix (Fin 2) (Fin 2) ℝ)
          + Matrix.vecMulVec ![1, 1] ![1, 1]) *ᵥ x.1)) + (x.2 0) ^ 2))) := by
  have h := (MathlibExt.Physics.equipartition_quadratic (kB := 1) (T := 1) (β := 1)
    (by norm_num) (by norm_num) (by norm_num) (d := 1)
    (K := fun z : Fin 1 → ℝ => (z 0) ^ 2) testK_meas testK_int testK_pos).2
    2 _ testA_posDef
  obtain ⟨-, -, hP, hI, -, -⟩ := h
  exact ⟨hP, hI⟩

end MathlibExtTest.Physics.Equipartition
