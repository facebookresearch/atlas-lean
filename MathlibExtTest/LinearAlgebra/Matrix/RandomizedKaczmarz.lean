/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.RandomizedKaczmarz

/-! Tests for row sampling, exact one-step recovery, and sharpness of the expected rate. -/

open Matrix MeasureTheory ProbabilityTheory Matrix.RandomizedKaczmarz

private abbrev E (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) := EuclideanSpace 𝕜 (Fin n)

-- A consistent complex system with two equations and one unknown: even if one row is zero,
-- almost surely the sampled row is nonzero and the first iterate is the solution.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin 2) (Fin 1) ℂ) (hA : LinearIndependent ℂ A.col) (x y : E ℂ 1)
    (I : ℕ → Ω → Fin 2) (hI : ∀ j, Measurable (I j)) (hind : iIndepFun I μ) :
    let a (i : Fin 2) : E ℂ 1 := WithLp.toLp 2 (star (A i))
    (∀ j i, μ ((I j) ⁻¹' {i}) = ENNReal.ofReal (‖a i‖ ^ 2 / ∑ l, ‖a l‖ ^ 2)) →
      ∀ᵐ ω ∂μ, (∀ j, a (I j ω) ≠ 0) ∧
        y + ((A.toEuclideanLin x (I 0 ω) - A.toEuclideanLin y (I 0 ω)) /
          (‖a (I 0 ω)‖ ^ 2 : ℝ)) • a (I 0 ω) = x := by
  intro a hp
  have h := randomized_kaczmarz_converges_in_expectation (n := 0) (r := 1) (μ := μ) A hA x y
  obtain ⟨hnz, -, hfirst⟩ := h.2.2.2.2.1 I hI hind hp
  exact hnz.and (hfirst rfl).2

-- Specializing the geometric bound at k = 1 removes the history fold: the integral is over
-- the concrete, random first correction rather than a recursively defined scalar.
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : LinearIndependent ℝ A.col) (x y : E ℝ 2)
    (I : ℕ → Ω → Fin 2) (hI : ∀ j, Measurable (I j)) (hind : iIndepFun I μ) :
    let a (i : Fin 2) : E ℝ 2 := WithLp.toLp 2 (A i)
    let F₂ := ∑ i, ‖a i‖ ^ 2
    let κ := √F₂ / A.toEuclideanLin.singularValues 1
    (∀ j i, μ ((I j) ⁻¹' {i}) = ENNReal.ofReal (‖a i‖ ^ 2 / F₂)) →
      (∫ ω, ‖y + ((A.toEuclideanLin x (I 0 ω) - A.toEuclideanLin y (I 0 ω)) /
        ‖a (I 0 ω)‖ ^ 2) • a (I 0 ω) - x‖ ^ 2 ∂μ) ≤ (1 - κ⁻¹ ^ 2) * ‖y - x‖ ^ 2 := by
  intro a F₂ κ hp
  have h := randomized_kaczmarz_converges_in_expectation (n := 1) (r := 0) (μ := μ) A hA x y
  have hdraw := h.2.2.2.2.1 I hI hind (by simpa [a, F₂] using hp)
  simpa [List.ofFn_succ, κ, a, F₂] using hdraw.2.1 1

-- At two equations in two unknowns, q = 1 gives an admissible condition number √2. The
-- worst-case example starts a unit distance from zero, and after one step has mean square 1/2.
example : ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (u : E ℝ 2),
    LinearIndependent ℝ B.col ∧ ‖u‖ = 1 ∧
      let a (i : Fin 2) : E ℝ 2 := WithLp.toLp 2 (B i)
      (∑ i, (‖a i‖ ^ 2 / ∑ j, ‖a j‖ ^ 2) *
        ‖u + ((0 - B.toEuclideanLin u i) / ‖a i‖ ^ 2) • a i‖ ^ 2) = 1 / 2 := by
  have hu : LinearIndependent ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ).col :=
    Matrix.linearIndependent_col_iff_isUnit.mpr isUnit_one
  have h := randomized_kaczmarz_converges_in_expectation (n := 1) (r := 0)
    (μ := Measure.dirac ()) _ hu 0 0
  obtain ⟨B, u, hB, -, hu₁, hall⟩ := h.2.2.2.2.2 (by decide) 1 (by decide) (by decide)
  refine ⟨B, u, hB, hu₁, ?_⟩
  have he := hall 1
  rw [← (Fin.consEquiv (fun _ : Fin 1 => Fin 2)).sum_comp, Fintype.sum_prod_type] at he
  simpa [List.ofFn_succ, Fin.prod_univ_succ, inv_pow, Real.sq_sqrt, Finset.sum_const,
    Fin.sum_univ_two, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num] using he
