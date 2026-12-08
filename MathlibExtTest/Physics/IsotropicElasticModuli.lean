/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Physics.IsotropicElasticModuli
import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for isotropic elastic moduli

An explicit isotropic strain map with `Y = 12` and `σ = 1/4` satisfies generalized Hooke's
law. Tests check compressive and tensile hydrostatic loading, nonzero pure shear, nonzero
uniaxial strain, inverse reconstruction, unique admissible parameters for positive moduli,
and the two one-sided divergent limits. A second modulus pair has negative Poisson's ratio.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books, 2010, Sections 38-1 and 38-2, Eqs. (38.6)–(38.20), and
Section 39-2.
-/

open Filter Topology Matrix

namespace MathlibExtTest.Physics.IsotropicElasticModuli

private noncomputable def strain (S : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (5 / 48 : ℝ) • S - (trace S / 48) • 1

private theorem strain_hooke (Q : Matrix (Fin 3) (Fin 3) ℝ) (s : Fin 3 → ℝ)
    (hQ : Qᵀ * Q = 1) :
    strain (Q * diagonal s * Qᵀ) =
      Q * diagonal (fun i => (s i - (1 / 4 : ℝ) * (∑ j, s j - s i)) / 12) * Qᵀ := by
  have hQQ : Q * Qᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin 3))).mp hQ
  have hd : diagonal (fun i => (s i - (1 / 4 : ℝ) * (∑ j, s j - s i)) / 12) =
      (5 / 48 : ℝ) • diagonal s - ((∑ j, s j) / 48) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
      ring
    · simp [hij]
  rw [strain, trace_mul_cycle, hQ, one_mul, trace_diagonal, hd]
  simp [Matrix.mul_sub, Matrix.sub_mul, hQQ]

example : trace (strain ((-6 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) = -3 / 4 ∧
    trace (strain ((4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) = 1 / 2 := by
  have h := MathlibExt.Physics.isotropic_elastic_moduli
    (Y := 12) (σ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) strain strain_hooke
  constructor
  · have hc := h.1.2.2 6
    norm_num at hc ⊢
    exact hc
  · have ht := h.1.2.2 (-4)
    norm_num at ht ⊢
    exact ht

example : 2 * strain !![0, 3, 0; 3, 0, 0; 0, 0, 0] 0 1 = 5 / 8 := by
  have h := MathlibExt.Physics.isotropic_elastic_moduli
    (Y := 12) (σ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) strain strain_hooke
  have hs := h.2.1 3
  norm_num at hs
  linarith

example (s₂ s₃ : ℝ) (h₂ : strain (diagonal ![9, s₂, s₃]) 1 1 = 0)
    (h₃ : strain (diagonal ![9, s₂, s₃]) 2 2 = 0) :
    s₂ = 3 ∧ s₃ = 3 ∧ strain (diagonal ![9, s₂, s₃]) 0 0 = 5 / 8 := by
  have h := MathlibExt.Physics.isotropic_elastic_moduli
    (Y := 12) (σ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) strain strain_hooke
  have hu := h.2.2.1 9 s₂ s₃ h₂ h₃
  norm_num at hu
  exact ⟨hu.1, hu.2.1, by linarith [hu.2.2]⟩

example (K μ : ℝ) (hK : K = 12 / (3 * (1 - 2 * (1 / 4 : ℝ))))
    (hμ : μ = 12 / (2 * (1 + (1 / 4 : ℝ)))) :
    0 < K ∧ 0 < μ ∧ (12 : ℝ) = 9 * K * μ / (3 * K + μ) ∧
      (1 / 4 : ℝ) = (3 * K - 2 * μ) / (2 * (3 * K + μ)) := by
  have h := MathlibExt.Physics.isotropic_elastic_moduli
    (Y := 12) (σ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) strain strain_hooke
  exact ⟨by simpa only [← hK] using h.1.1, by simpa only [← hμ] using h.1.2.1,
    by simpa only [← hK, ← hμ] using h.2.2.2.1⟩

example (p : ℝ × ℝ) (hp : 0 < p.1 ∧ -1 < p.2 ∧ p.2 < 1 / 2 ∧
    p.1 / (3 * (1 - 2 * p.2)) = 8 ∧ p.1 / (2 * (1 + p.2)) = 24 / 5) :
    p = (12, 1 / 4) := by
  have h := MathlibExt.Physics.isotropic_elastic_moduli
    (Y := 12) (σ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) strain strain_hooke
  obtain ⟨q, _, huniq⟩ := h.2.2.2.2.1 8 (24 / 5) (by norm_num) (by norm_num)
  exact (huniq p hp).trans (huniq (12, 1 / 4) (by norm_num)).symm

example : ∃ p : ℝ × ℝ, 0 < p.1 ∧ -1 < p.2 ∧ p.2 < 1 / 2 ∧
    p.1 / (3 * (1 - 2 * p.2)) = 2 ∧ p.1 / (2 * (1 + p.2)) = 6 ∧ p = (9, -1 / 4) := by
  have h := MathlibExt.Physics.isotropic_elastic_moduli
    (Y := 12) (σ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) strain strain_hooke
  obtain ⟨p, hp, huniq⟩ := h.2.2.2.2.1 2 6 (by norm_num) (by norm_num)
  have he : p = (9, -1 / 4) := (huniq (9, -1 / 4) (by norm_num)).symm
  exact ⟨p, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2, he⟩

example : Tendsto (fun τ : ℝ => 12 / (3 * (1 - 2 * τ))) (𝓝[<] (1 / 2)) atTop := by
  have h := MathlibExt.Physics.isotropic_elastic_moduli
    (Y := 12) (σ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) strain strain_hooke
  exact h.2.2.2.2.2.1

example : Tendsto (fun τ : ℝ => 12 / (2 * (1 + τ))) (𝓝[>] (-1)) atTop := by
  have h := MathlibExt.Physics.isotropic_elastic_moduli
    (Y := 12) (σ := 1 / 4) (by norm_num) (by norm_num) (by norm_num) strain strain_hooke
  exact h.2.2.2.2.2.2

end MathlibExtTest.Physics.IsotropicElasticModuli
