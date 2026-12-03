/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.UStatisticCLT

/-!
# Tests for Hoeffding's central limit theorem for U-statistics

* A kernel of degree zero: the U-statistic is the constant itself and the limit is the point mass
  at `0`.
* The average kernel `(y₀ + y₁) / 2` of degree two: its first projection is `(y + E X) / 2`, so
  `m² σ₁² = 4 · Var X / 4 = Var X` and the theorem gives the classical central limit theorem for
  the sample mean.
* A degenerate kernel of degree two under a fair coin: its first projection vanishes, so
  `σ₁² = 0` and the limit is the point mass at `0`.
-/

@[expose] public section

namespace UStatisticCLTTest

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

/-! ### Degree zero -/

/-- The U-statistic of a constant kernel of degree zero is that constant, for every sample. -/
example (c : ℝ) {n : ℕ} (x : Fin n → ℝ) : uStatistic (fun _ : Fin 0 → ℝ => c) x = c := by
  simp [uStatistic]

/-- Degree zero: `√n (U_n - θ) = 0`, and the theorem's limit `N(0, 0² σ₁²)` is the point mass at
`0`. -/
example (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → ℝ) => √n * (uStatistic (fun _ : Fin 0 → ℝ => c) x - c))
      atTop id (fun n => Measure.pi fun _ : Fin n => μ) (Measure.dirac 0) := by
  have h := NormalTheoryWanted.tendstoInDistribution_uStatistic μ (h := fun _ : Fin 0 → ℝ => c)
    (fun _ _ => rfl) (memLp_const c)
  simpa [gaussianReal_zero_var] using h

/-! ### Degree two: the average kernel -/

private theorem integral_pi_eval (μ : Measure ℝ) [IsProbabilityMeasure μ] {k : ℕ} (i : Fin k) :
    ∫ z : Fin k → ℝ, z i ∂(Measure.pi fun _ => μ) = ∫ t, t ∂μ := by
  have hmp := measurePreserving_eval (fun _ : Fin k => μ) i
  have he := integral_map (f := fun t : ℝ => t) hmp.aemeasurable
    (hmp.map_eq.symm ▸ aestronglyMeasurable_id)
  rw [hmp.map_eq] at he
  exact he.symm

/-- The first Hoeffding projection of the average kernel of degree two is
`h₁(y) = (y + E X) / 2`. -/
theorem hoeffdingProj_average (μ : Measure ℝ) [IsProbabilityMeasure μ] (hX : Integrable id μ)
    (y : Fin 1 → ℝ) :
    hoeffdingProj μ (fun z : Fin 2 → ℝ => (z 0 + z 1) / 2) 1 y = (y 0 + ∫ t, t ∂μ) / 2 := by
  have hint : Integrable (fun z : Fin (2 - 1) → ℝ => z 0) (Measure.pi fun _ => μ) :=
    (measurePreserving_eval (fun _ : Fin (2 - 1) => μ) 0).integrable_comp_of_integrable hX
  simp [hoeffdingProj, integral_div, integral_add (integrable_const _) hint, integral_pi_eval]

/-- Degree two, average kernel: the U-statistic is the sample mean and `m² σ₁² = Var X`, so the
theorem gives the classical central limit theorem `√n (X̄ₙ - E X) ⇒ N(0, Var X)`. -/
example (μ : Measure ℝ) [IsProbabilityMeasure μ] (hX : MemLp id 2 μ) :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → ℝ) =>
        √n * (uStatistic (fun z : Fin 2 → ℝ => (z 0 + z 1) / 2) x - ∫ t, t ∂μ))
      atTop id (fun n => Measure.pi fun _ : Fin n => μ) (gaussianReal 0 Var[id; μ].toNNReal) := by
  have hsymm (σ : Equiv.Perm (Fin 2)) (y : Fin 2 → ℝ) :
      ((y ∘ σ) 0 + (y ∘ σ) 1) / 2 = (y 0 + y 1) / 2 := by
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have hcases : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
    rcases hcases (σ 0) (σ 1) h01 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp only [Function.comp_apply, ha, hb]
    · simp only [Function.comp_apply, ha, hb]
      ring
  have hcoord (i : Fin 2) : MemLp (fun z : Fin 2 → ℝ => z i) 2 (Measure.pi fun _ => μ) :=
    hX.comp_measurePreserving (measurePreserving_eval _ i)
  have hh : MemLp (fun z : Fin 2 → ℝ => (z 0 + z 1) / 2) 2 (Measure.pi fun _ => μ) :=
    by simpa [div_eq_mul_inv] using ((hcoord 0).add (hcoord 1)).mul_const (2 : ℝ)⁻¹
  have hθ : ∫ z : Fin 2 → ℝ, (z 0 + z 1) / 2 ∂(Measure.pi fun _ => μ) = ∫ t, t ∂μ := by
    rw [integral_div, integral_add ((hcoord 0).integrable one_le_two)
      ((hcoord 1).integrable one_le_two), integral_pi_eval, integral_pi_eval]
    ring
  have hproj : hoeffdingProj μ (fun z : Fin 2 → ℝ => (z 0 + z 1) / 2) 1 =
      fun y => (y 0 + ∫ t, t ∂μ) / 2 :=
    funext (hoeffdingProj_average μ (hX.integrable one_le_two))
  have hvar : Var[fun y : Fin 1 → ℝ => (y 0 + ∫ t, t ∂μ) / 2; Measure.pi fun _ => μ] =
      Var[id; μ] / 4 := by
    rw [(measurePreserving_eval (fun _ : Fin 1 => μ) 0).variance_fun_comp
      (f := fun t => (t + ∫ t, t ∂μ) / 2) (by fun_prop)]
    have he : (fun t : ℝ => (t + ∫ t, t ∂μ) / 2) = fun t => 2⁻¹ * (id t + ∫ t, t ∂μ) := by
      funext t
      simp only [id]
      ring
    rw [he, variance_const_mul, variance_add_const aestronglyMeasurable_id]
    ring
  have h := NormalTheoryWanted.tendstoInDistribution_uStatistic μ hsymm hh
  rw [hθ, hproj, hvar] at h
  convert h using 3
  push_cast
  ring

/-! ### Degree two: a degenerate kernel -/

/-- The fair coin on `{0, 1} ⊆ ℝ`. -/
noncomputable def fairCoin : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 1)

instance isProbabilityMeasure_fairCoin : IsProbabilityMeasure fairCoin := by
  constructor
  simp [fairCoin, ENNReal.inv_two_add_inv_two]

private theorem integral_fairCoin (g : ℝ → ℝ) : ∫ t, g t ∂fairCoin = (g 0 + g 1) / 2 := by
  rw [fairCoin, integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
    (integrable_dirac (by simp)), integral_dirac, integral_dirac]
  simp
  ring

private theorem integral_pi_fairCoin {k : ℕ} (i : Fin k) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ z : Fin k → ℝ, g (z i) ∂(Measure.pi fun _ => fairCoin) = (g 0 + g 1) / 2 := by
  have hmp := measurePreserving_eval (fun _ : Fin k => fairCoin) i
  have he := integral_map (f := g) hmp.aemeasurable (hmp.map_eq.symm ▸ hg.aestronglyMeasurable)
  rw [hmp.map_eq, integral_fairCoin] at he
  exact he.symm

/-- A degenerate kernel: under the fair coin, `(y₀ - 1/2)(y₁ - 1/2)` has first projection `0`, so
`σ₁² = 0`, and the theorem's limit is the point mass at `0`. -/
example :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → ℝ) =>
        √n * uStatistic (fun z : Fin 2 → ℝ => (z 0 - 1 / 2) * (z 1 - 1 / 2)) x)
      atTop id (fun n => Measure.pi fun _ : Fin n => fairCoin) (Measure.dirac 0) := by
  have hsymm (σ : Equiv.Perm (Fin 2)) (y : Fin 2 → ℝ) :
      ((y ∘ σ) 0 - 1 / 2) * ((y ∘ σ) 1 - 1 / 2) = (y 0 - 1 / 2) * (y 1 - 1 / 2) := by
    have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have hcases : ∀ a b : Fin 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
    rcases hcases (σ 0) (σ 1) h01 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · simp only [Function.comp_apply, ha, hb]
    · simp only [Function.comp_apply, ha, hb]
      ring
  have hcoin : ∀ᵐ t ∂fairCoin, t = 0 ∨ t = 1 := by
    refine Measure.ae_smul_measure ?_ _
    rw [ae_add_measure_iff, ae_dirac_eq, ae_dirac_eq]
    simp
  have hpi : ∀ᵐ y ∂(Measure.pi fun _ : Fin 2 => fairCoin), ∀ i, y i = 0 ∨ y i = 1 := by
    rw [ae_all_iff]
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin 2 => fairCoin) (i := i)).eventually hcoin
  have hh : MemLp (fun z : Fin 2 → ℝ => (z 0 - 1 / 2) * (z 1 - 1 / 2)) 2
      (Measure.pi fun _ => fairCoin) := by
    refine MemLp.of_bound (by fun_prop : Continuous fun z : Fin 2 → ℝ =>
      (z 0 - 1 / 2) * (z 1 - 1 / 2)).aestronglyMeasurable 1 ?_
    filter_upwards [hpi] with y hy
    rcases hy 0 with h0 | h0 <;> rcases hy 1 with h1 | h1 <;> norm_num [h0, h1]
  have hz (k : ℕ) (i : Fin k) :
      ∫ z : Fin k → ℝ, (z i - 2⁻¹) ∂(Measure.pi fun _ => fairCoin) = 0 := by
    rw [integral_pi_fairCoin i (g := fun t => t - 2⁻¹) (by fun_prop)]
    norm_num
  have hproj : hoeffdingProj fairCoin (fun z : Fin 2 → ℝ => (z 0 - 1 / 2) * (z 1 - 1 / 2)) 1 =
      0 := by
    funext y
    simp [hoeffdingProj, integral_const_mul, hz]
  have hθ : ∫ z : Fin 2 → ℝ, (z 0 - 1 / 2) * (z 1 - 1 / 2) ∂(Measure.pi fun _ => fairCoin) = 0 := by
    rw [← integral_hoeffdingProj_one fairCoin hh, hproj, Pi.zero_def, integral_const, smul_zero]
  have h := NormalTheoryWanted.tendstoInDistribution_uStatistic fairCoin hsymm hh
  rw [hθ, hproj] at h
  simpa [variance_zero, gaussianReal_zero_var] using h

end UStatisticCLTTest
