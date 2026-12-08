/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Distributions.SnedecorF
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
import MathlibExt.Probability.Distributions.Gamma

/-! # Power gain from a correlated unaffected trait in two-trait QTL tests

This module defines the two-trait covariance matrix `covariance`, the single-trait
noncentrality `singleTraitNoncentrality`, the joint noncentrality `jointNoncentrality`,
the noncentral `F(2,d;λ)` law `noncentralFMeasure` and its rejection probability
`jointPower`, and proves `jointPower_tendsto_one`: for nonempty groups with `n₁ + n₂ > 3`,
`σ₁, σ₂ > 0`, `δ₁ ≠ 0` and `c > 0`, with denominator degree of freedom `n₁ + n₂ - 3`,
at zero noncentrality the joint law is the central Snedecor law, on `(-1,1)` the joint
noncentrality equals `(n₁n₂/n)δ₁²/(σ₁²(1-ρ²)) = λ₁/(1-ρ²)`, the joint noncentrality tends
to `+∞` and the power at threshold `c` tends to `1` as `ρ` tends to `±1` from within
`(-1,1)`.

Source: R. Cheng, J. Borevitz and R. W. Doerge, "Selecting informative traits for multivariate
quantitative trait locus mapping helps to gain optimal power", Genetics 195(3) (2013),
683–691, Equations (1)–(2) and Proposition 1, https://doi.org/10.1534/genetics.113.155937.
-/

@[expose] public section

namespace WantedExt.Biology.CorrelatedUnaffectedTraitPowerWanted

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

/-- The common within-genotype covariance matrix of the two traits, with standard deviations
$\sigma_1, \sigma_2$ and correlation $\rho$:
$$\Sigma = \begin{pmatrix} \sigma_1^2 & \rho\sigma_1\sigma_2 \\
\rho\sigma_1\sigma_2 & \sigma_2^2 \end{pmatrix}.$$ -/
def covariance (σ₁ σ₂ ρ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![σ₁ ^ 2, ρ * σ₁ * σ₂; ρ * σ₁ * σ₂, σ₂ ^ 2]

/-- The noncentrality of the single-trait test, with group sizes $n_1, n_2$:
$$\lambda_1 = \frac{n_1 n_2}{n_1 + n_2} \cdot \frac{\delta_1^2}{\sigma_1^2},$$
with $x/0 = 0$. -/
noncomputable def singleTraitNoncentrality (n₁ n₂ : ℕ) (δ₁ σ₁ : ℝ) : ℝ :=
  ((n₁ : ℝ) * n₂ / (n₁ + n₂)) * δ₁ ^ 2 / σ₁ ^ 2

/-- The noncentrality of the joint test for the effect vector $\delta = (\delta_1, 0)$:
$$\lambda_2 = \frac{n_1 n_2}{n_1 + n_2}\, \delta^{\mathsf T} \Sigma^{-1} \delta,$$
with $\Sigma$ the within-genotype covariance matrix of the two traits and $x/0 = 0$. For
singular $\Sigma$ the inverse is taken to be the zero matrix. Cheng, Borevitz and Doerge (2013)
use it for nonsingular $\Sigma$ ($\sigma_1, \sigma_2 > 0$, $|\rho| < 1$). -/
noncomputable def jointNoncentrality (n₁ n₂ : ℕ) (δ₁ σ₁ σ₂ ρ : ℝ) : ℝ :=
  ((n₁ : ℝ) * n₂ / (n₁ + n₂)) *
    dotProduct ![δ₁, 0] ((covariance σ₁ σ₂ ρ)⁻¹.mulVec ![δ₁, 0])

/-- Noncentral `F(2,d;λ)` law: `(Z₁² + Z₂²)/2` divided by `V/d`, with independent
`Z₁ ~ N(√λ,1)`, `Z₂ ~ N(0,1)`, and `V ~ χ²_d`. The interpretation uses `λ ≥ 0`;
for negative inputs `Real.sqrt` is totalized to zero. Positive `d` makes this a probability
measure, and division on the null event `V = 0` retains Lean's totalized value. -/
noncomputable def noncentralFMeasure (d : ℕ) (hd : 0 < d) (nc : ℝ) :
    ProbabilityMeasure ℝ := by
  letI := isProbabilityMeasure_chiSquareMeasure hd
  exact ⟨(((gaussianReal (Real.sqrt nc) 1).prod (gaussianReal 0 1)).prod
    (chiSquareMeasure d)).map
      (fun x : (ℝ × ℝ) × ℝ => ((x.1.1 ^ 2 + x.1.2 ^ 2) / 2) / (x.2 / d)),
    inferInstance⟩

/-- Rejection probability for the joint test's alternative `F(2,d;λ)` law at the fixed
finite threshold `c`. The rejection event is the Borel set `Ioi c`. -/
noncomputable def jointPower (d : ℕ) (hd : 0 < d) (nc c : ℝ) : ℝ :=
  (noncentralFMeasure d hd nc : Measure ℝ).real (Ioi c)

private theorem quadForm_eq (σ₁ σ₂ ρ δ₁ : ℝ) (hσ₁ : σ₁ ≠ 0) (hσ₂ : σ₂ ≠ 0)
    (hρ : (1 : ℝ) - ρ ^ 2 ≠ 0) :
    dotProduct ![δ₁, 0] ((covariance σ₁ σ₂ ρ)⁻¹.mulVec ![δ₁, 0]) =
      δ₁ ^ 2 / (σ₁ ^ 2 * (1 - ρ ^ 2)) := by
  have hD : σ₁ ^ 2 * σ₂ ^ 2 * (1 - ρ ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hσ₁) (pow_ne_zero 2 hσ₂)) hρ
  have hinv : (covariance σ₁ σ₂ ρ)⁻¹ =
      (σ₁ ^ 2 * σ₂ ^ 2 * (1 - ρ ^ 2))⁻¹ • !![σ₂ ^ 2, -(ρ * σ₁ * σ₂); -(ρ * σ₁ * σ₂), σ₁ ^ 2] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [covariance, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp <;> ring
  rw [hinv]
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  field_simp

private theorem interior_eq (n₁ n₂ : ℕ) (δ₁ σ₁ σ₂ ρ : ℝ)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : ρ ∈ Ioo (-1 : ℝ) 1) :
    jointNoncentrality n₁ n₂ δ₁ σ₁ σ₂ ρ =
      singleTraitNoncentrality n₁ n₂ δ₁ σ₁ / (1 - ρ ^ 2) := by
  rw [mem_Ioo] at hρ
  have hρ2 : ρ ^ 2 < 1 := by nlinarith [hρ.1, hρ.2, sq_nonneg (ρ + 1), sq_nonneg (ρ - 1)]
  have h1ρ : (0 : ℝ) < 1 - ρ ^ 2 := by linarith
  have hqf := quadForm_eq σ₁ σ₂ ρ δ₁ (ne_of_gt hσ₁) (ne_of_gt hσ₂) (ne_of_gt h1ρ)
  rw [jointNoncentrality, hqf, singleTraitNoncentrality]
  field_simp

private theorem lambda1_pos (n₁ n₂ : ℕ) (δ₁ σ₁ : ℝ)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hδ₁ : δ₁ ≠ 0) (hσ₁ : 0 < σ₁) :
    0 < singleTraitNoncentrality n₁ n₂ δ₁ σ₁ := by
  rw [singleTraitNoncentrality]
  apply div_pos
  · apply mul_pos
    · apply div_pos
      · exact mul_pos (Nat.cast_pos.mpr hn₁) (Nat.cast_pos.mpr hn₂)
      · exact add_pos (Nat.cast_pos.mpr hn₁) (Nat.cast_pos.mpr hn₂)
    · exact sq_pos_of_ne_zero hδ₁
  · exact sq_pos_of_ne_zero (ne_of_gt hσ₁)

private theorem interior_forall (n₁ n₂ : ℕ) (δ₁ σ₁ σ₂ : ℝ)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hδ₁ : δ₁ ≠ 0) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    ∀ ρ ∈ Ioo (-1 : ℝ) 1,
      0 < jointNoncentrality n₁ n₂ δ₁ σ₁ σ₂ ρ ∧
      jointNoncentrality n₁ n₂ δ₁ σ₁ σ₂ ρ =
        ((n₁ : ℝ) * n₂ / (n₁ + n₂)) * δ₁ ^ 2 / (σ₁ ^ 2 * (1 - ρ ^ 2)) ∧
      jointNoncentrality n₁ n₂ δ₁ σ₁ σ₂ ρ =
        singleTraitNoncentrality n₁ n₂ δ₁ σ₁ / (1 - ρ ^ 2) := by
  intro ρ hρ
  have hthird := interior_eq n₁ n₂ δ₁ σ₁ σ₂ ρ hn₁ hn₂ hσ₁ hσ₂ hρ
  rw [mem_Ioo] at hρ
  have hρ2 : ρ ^ 2 < 1 := by nlinarith [hρ.1, hρ.2, sq_nonneg (ρ + 1), sq_nonneg (ρ - 1)]
  have h1ρ : (0 : ℝ) < 1 - ρ ^ 2 := by linarith
  have h1ρ' : (1 : ℝ) - ρ ^ 2 ≠ 0 := ne_of_gt h1ρ
  have hσ₁' : σ₁ ≠ 0 := ne_of_gt hσ₁
  have hσ₂' : σ₂ ≠ 0 := ne_of_gt hσ₂
  have hK : (0 : ℝ) < (n₁ : ℝ) * n₂ / (n₁ + n₂) := by
    apply div_pos
    · exact mul_pos (Nat.cast_pos.mpr hn₁) (Nat.cast_pos.mpr hn₂)
    · exact add_pos (Nat.cast_pos.mpr hn₁) (Nat.cast_pos.mpr hn₂)
  have hqf := quadForm_eq σ₁ σ₂ ρ δ₁ hσ₁' hσ₂' h1ρ'
  have hqfpos : (0 : ℝ) < δ₁ ^ 2 / (σ₁ ^ 2 * (1 - ρ ^ 2)) := by
    apply div_pos
    · exact sq_pos_of_ne_zero hδ₁
    · exact mul_pos (sq_pos_of_ne_zero hσ₁') h1ρ
  have hlam : jointNoncentrality n₁ n₂ δ₁ σ₁ σ₂ ρ =
      ((n₁ : ℝ) * n₂ / (n₁ + n₂)) * (δ₁ ^ 2 / (σ₁ ^ 2 * (1 - ρ ^ 2))) := by
    rw [jointNoncentrality, hqf]
  refine ⟨?_, ?_, ?_⟩
  · rw [hlam]
    exact mul_pos hK hqfpos
  · rw [hlam]
    field_simp
  · exact hthird

private theorem endpoint_div (n₁ n₂ : ℕ) (δ₁ σ₁ σ₂ : ℝ) (s : ℝ)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hδ₁ : δ₁ ≠ 0) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hs : s ^ 2 = 1) :
    Tendsto (jointNoncentrality n₁ n₂ δ₁ σ₁ σ₂) (𝓝[Ioo (-1 : ℝ) 1] s) atTop := by
  set C := singleTraitNoncentrality n₁ n₂ δ₁ σ₁ with hC
  have hCpos : 0 < C := lambda1_pos n₁ n₂ δ₁ σ₁ hn₁ hn₂ hδ₁ hσ₁
  have hcont : Tendsto (fun ρ : ℝ => 1 - ρ ^ 2) (𝓝[Ioo (-1 : ℝ) 1] s) (𝓝 (1 - s ^ 2)) :=
    ((continuous_const.sub (continuous_id.pow 2)).tendsto s).mono_left nhdsWithin_le_nhds
  rw [hs] at hcont
  norm_num at hcont
  have hev : ∀ᶠ ρ in 𝓝[Ioo (-1 : ℝ) 1] s, (1 : ℝ) - ρ ^ 2 ∈ Ioi (0 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    rw [mem_Ioo] at hρ
    have hρ2 : ρ ^ 2 < 1 := by nlinarith [hρ.1, hρ.2, sq_nonneg (ρ + 1), sq_nonneg (ρ - 1)]
    exact mem_Ioi.mpr (by linarith)
  have hpos : Tendsto (fun ρ : ℝ => 1 - ρ ^ 2) (𝓝[Ioo (-1 : ℝ) 1] s) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcont, hev⟩
  have hinv := Filter.Tendsto.inv_tendsto_nhdsGT_zero hpos
  have hmul := Filter.Tendsto.const_mul_atTop hCpos hinv
  have heq : jointNoncentrality n₁ n₂ δ₁ σ₁ σ₂ =ᶠ[𝓝[Ioo (-1 : ℝ) 1] s]
      fun ρ => C * (fun ρ : ℝ => 1 - ρ ^ 2)⁻¹ ρ := by
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    rw [interior_eq n₁ n₂ δ₁ σ₁ σ₂ ρ hn₁ hn₂ hσ₁ hσ₂ hρ, hC, div_eq_mul_inv]
    rfl
  exact Filter.Tendsto.congr' heq.symm hmul

private theorem sum_sq_map_eq_chiSquare_two :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2)
      = chiSquareMeasure 2 := by
  have h2 : ((2 : ℕ) : ℝ) / 2 = 1 := by norm_num
  have hchi2 : chiSquareMeasure 2 = gammaMeasure 1 (1 / 2) := by
    rw [chiSquareMeasure, h2]
  rw [hchi2]
  refine eq_gammaMeasure_of_mgf_eq (by norm_num) (by norm_num) ?_
  funext t
  by_cases ht : t < 1 / 2
  · have hint1 : Integrable (fun z : ℝ => Real.exp (t * z ^ 2)) (gaussianReal 0 1) :=
      integrable_exp_mul_sq_stdGaussian ht
    have h2 : Integrable (fun p : ℝ × ℝ => Real.exp (t * p.1 ^ 2) * Real.exp (t * p.2 ^ 2))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := hint1.mul_prod hint1
    have hexp : (fun p : ℝ × ℝ => Real.exp (t * (p.1 ^ 2 + p.2 ^ 2)))
        = fun p => Real.exp (t * p.1 ^ 2) * Real.exp (t * p.2 ^ 2) := by
      funext p
      rw [mul_add, Real.exp_add]
    have hS : Integrable (fun p : ℝ × ℝ => Real.exp (t * (p.1 ^ 2 + p.2 ^ 2)))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
      rw [hexp]
      exact h2
    have hSmeas : AEMeasurable (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2)
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by fun_prop
    have hexpS : AEStronglyMeasurable (fun s : ℝ => Real.exp (t * s))
        (((gaussianReal 0 1).prod (gaussianReal 0 1)).map fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) :=
      ((measurable_const_mul t).exp).aestronglyMeasurable
    have hSint : Integrable
        ((fun s : ℝ => Real.exp (t * s)) ∘ (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) := hS
    have hint : Integrable (fun s : ℝ => Real.exp (t * s))
        (((gaussianReal 0 1).prod (gaussianReal 0 1)).map fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) :=
      (integrable_map_measure hexpS hSmeas).mpr hSint
    have hfactor : (∫ z : ℝ, Real.exp (t * z ^ 2) ∂(gaussianReal 0 1))
        = (Real.sqrt (1 - 2 * t))⁻¹ := by
      have hmgf : (∫ z : ℝ, Real.exp (t * z ^ 2) ∂(gaussianReal 0 1))
          = mgf (fun x : ℝ => x ^ 2) (gaussianReal 0 1) t := by simp only [mgf]
      rw [hmgf, mgf_sq_stdGaussian]
    have h12t : (0 : ℝ) < 1 - 2 * t := by linarith
    have hclose : (Real.sqrt (1 - 2 * t))⁻¹ * (Real.sqrt (1 - 2 * t))⁻¹
        = ((1 / 2 : ℝ) / (1 / 2 - t)) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      have hsqrt : (Real.sqrt (1 - 2 * t)) ^ 2 = 1 - 2 * t :=
        Real.sq_sqrt (le_of_lt h12t)
      have hhalf : (0 : ℝ) < 1 / 2 - t := by linarith
      calc (Real.sqrt (1 - 2 * t))⁻¹ * (Real.sqrt (1 - 2 * t))⁻¹
          = ((Real.sqrt (1 - 2 * t)) ^ 2)⁻¹ := by rw [← mul_inv, sq]
        _ = (1 - 2 * t)⁻¹ := by rw [hsqrt]
        _ = (1 / 2) / (1 / 2 - t) := by
            have e1 : (1 : ℝ) - 2 * t ≠ 0 := ne_of_gt h12t
            have e2 : (1 / 2 : ℝ) - t ≠ 0 := ne_of_gt hhalf
            field_simp
    have hmgf_gamma : mgf id (gammaMeasure 1 (1 / 2)) t
        = ((1 / 2 : ℝ) / (1 / 2 - t)) ^ (1 : ℝ) :=
      mgf_gammaMeasure_of_lt (by norm_num) (by norm_num) ht
    calc mgf id (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
            fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) t
        = ∫ p : ℝ × ℝ, Real.exp (t * (p.1 ^ 2 + p.2 ^ 2))
            ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
          simp only [mgf, id_eq]
          rw [integral_map hSmeas hexpS]
      _ = ∫ p : ℝ × ℝ, Real.exp (t * p.1 ^ 2) * Real.exp (t * p.2 ^ 2)
            ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
          simp only [mul_add, Real.exp_add]
      _ = (∫ z : ℝ, Real.exp (t * z ^ 2) ∂(gaussianReal 0 1))
            * (∫ z : ℝ, Real.exp (t * z ^ 2) ∂(gaussianReal 0 1)) :=
          integral_prod_mul (fun z : ℝ => Real.exp (t * z ^ 2))
            (fun z : ℝ => Real.exp (t * z ^ 2))
      _ = (Real.sqrt (1 - 2 * t))⁻¹ * (Real.sqrt (1 - 2 * t))⁻¹ := by rw [hfactor]
      _ = ((1 / 2 : ℝ) / (1 / 2 - t)) ^ (1 : ℝ) := hclose
      _ = mgf id (gammaMeasure 1 (1 / 2)) t := hmgf_gamma.symm
  · have ht : (1 / 2 : ℝ) ≤ t := le_of_not_gt ht
    have ht0 : (0 : ℝ) ≤ t := by linarith
    have h1 : ((1 : ℕ) : ℝ) / 2 = 1 / 2 := by norm_num
    have hchi1 : chiSquareMeasure 1 = gammaMeasure (1 / 2) (1 / 2) := by
      rw [chiSquareMeasure, h1]
    have hnot1 : ¬Integrable (fun x : ℝ => Real.exp (t * x)) (chiSquareMeasure 1) := by
      rw [hchi1]
      exact not_integrable_exp_mul_gammaMeasure (by norm_num) (by norm_num) ht
    have hsq : AEMeasurable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by fun_prop
    have hexp1 : AEStronglyMeasurable (fun x : ℝ => Real.exp (t * x))
        ((gaussianReal 0 1).map fun x : ℝ => x ^ 2) :=
      ((measurable_const_mul t).exp).aestronglyMeasurable
    have hnotsq : ¬Integrable (fun z : ℝ => Real.exp (t * z ^ 2)) (gaussianReal 0 1) := by
      intro hcon
      have hcon' : Integrable ((fun x : ℝ => Real.exp (t * x)) ∘ (fun x : ℝ => x ^ 2))
          (gaussianReal 0 1) := hcon
      have hmap := (integrable_map_measure hexp1 hsq).mpr hcon'
      rw [gaussianReal_map_sq] at hmap
      exact hnot1 hmap
    have hν : ¬Integrable (fun s : ℝ => Real.exp (t * s))
        (((gaussianReal 0 1).prod (gaussianReal 0 1)).map fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) := by
      intro hcon
      have hSmeas : AEMeasurable (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2)
          ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by fun_prop
      have hexpS : AEStronglyMeasurable (fun s : ℝ => Real.exp (t * s))
          (((gaussianReal 0 1).prod (gaussianReal 0 1)).map fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) :=
        ((measurable_const_mul t).exp).aestronglyMeasurable
      have hprodS : Integrable
          ((fun s : ℝ => Real.exp (t * s)) ∘ (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2))
          ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
        (integrable_map_measure hexpS hSmeas).mp hcon
      have hle : ∀ᵐ p : ℝ × ℝ ∂((gaussianReal 0 1).prod (gaussianReal 0 1)),
          ‖Real.exp (t * p.1 ^ 2)‖ ≤
            ((fun s : ℝ => Real.exp (t * s)) ∘ (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2)) p := by
        filter_upwards with p
        change ‖Real.exp (t * p.1 ^ 2)‖ ≤ Real.exp (t * (p.1 ^ 2 + p.2 ^ 2))
        rw [Real.norm_eq_abs, abs_of_nonneg (le_of_lt (Real.exp_pos _))]
        apply Real.exp_le_exp.mpr
        have hsq2 : (0 : ℝ) ≤ p.2 ^ 2 := sq_nonneg _
        nlinarith [mul_nonneg ht0 hsq2]
      have hmeasp : AEStronglyMeasurable (fun p : ℝ × ℝ => Real.exp (t * p.1 ^ 2))
          ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by fun_prop
      have h1 : Integrable (fun p : ℝ × ℝ => Real.exp (t * p.1 ^ 2))
          ((gaussianReal 0 1).prod (gaussianReal 0 1)) := hprodS.mono' hmeasp hle
      have hne : (gaussianReal 0 1) ≠ 0 := IsProbabilityMeasure.ne_zero _
      have h1' : Integrable (fun z : ℝ => Real.exp (t * z ^ 2)) (gaussianReal 0 1) :=
        Integrable.of_comp_fst h1 hne
      exact hnotsq h1'
    have hlhs : mgf id (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) t = 0 := by
      simp only [mgf, id_eq]
      exact integral_undef hν
    have hrhs : mgf id (gammaMeasure 1 (1 / 2)) t = 0 := by
      simp only [mgf, id_eq]
      exact integral_undef
        (not_integrable_exp_mul_gammaMeasure (by norm_num) (by norm_num) ht)
    exact hlhs.trans hrhs.symm

private theorem central_eq (d : ℕ) (hd : 0 < d) :
    (noncentralFMeasure d hd 0 : Measure ℝ) = snedecorFMeasure 2 d := by
  have _inst := isProbabilityMeasure_chiSquareMeasure hd
  have hnc : (noncentralFMeasure d hd 0 : Measure ℝ)
      = (((gaussianReal 0 1).prod (gaussianReal 0 1)).prod (chiSquareMeasure d)).map
        (fun x : (ℝ × ℝ) × ℝ => ((x.1.1 ^ 2 + x.1.2 ^ 2) / 2) / (x.2 / d)) := by
    simp only [noncentralFMeasure, Real.sqrt_zero, ProbabilityMeasure.coe_mk]
  have hSmeas : Measurable (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) := by fun_prop
  have hV₁ : HasLaw (fun x : (ℝ × ℝ) × ℝ => x.1.1 ^ 2 + x.1.2 ^ 2) (chiSquareMeasure 2)
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).prod (chiSquareMeasure d)) := by
    refine { map_eq := ?_ }
    have hcomp : (fun x : (ℝ × ℝ) × ℝ => x.1.1 ^ 2 + x.1.2 ^ 2)
        = (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map hSmeas measurable_fst, measurePreserving_fst.map_eq]
    exact sum_sq_map_eq_chiSquare_two
  have hV₂ : HasLaw (fun x : (ℝ × ℝ) × ℝ => x.2) (chiSquareMeasure d)
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).prod (chiSquareMeasure d)) := by
    refine { map_eq := ?_ }
    have hcomp : (fun x : (ℝ × ℝ) × ℝ => x.2) = Prod.snd := rfl
    rw [hcomp, measurePreserving_snd.map_eq]
  have hV : IndepFun (fun x : (ℝ × ℝ) × ℝ => x.1.1 ^ 2 + x.1.2 ^ 2)
      (fun x : (ℝ × ℝ) × ℝ => x.2)
      (((gaussianReal 0 1).prod (gaussianReal 0 1)).prod (chiSquareMeasure d)) :=
    indepFun_prod (X := fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) (Y := id) hSmeas measurable_id
  have hratio := map_div_chiSquare_eq_snedecorF (d₁ := 2) (d₂ := d) (by norm_num) hd hV₁ hV₂ hV
  rw [hnc, ← hratio]
  congr 1

private theorem jointPower_eq (d : ℕ) (hd : 0 < d) (nc c : ℝ) :
    jointPower d hd nc c
      = (((gaussianReal (Real.sqrt nc) 1).prod (gaussianReal 0 1)).prod
        (chiSquareMeasure d)).real
        ((fun x : (ℝ × ℝ) × ℝ => ((x.1.1 ^ 2 + x.1.2 ^ 2) / 2) / (x.2 / d)) ⁻¹' Ioi c) := by
  have hF : Measurable
      (fun x : (ℝ × ℝ) × ℝ => ((x.1.1 ^ 2 + x.1.2 ^ 2) / 2) / (x.2 / d)) := by fun_prop
  rw [jointPower]
  simp only [noncentralFMeasure, ProbabilityMeasure.coe_mk, Measure.real,
    Measure.map_apply hF measurableSet_Ioi]

private theorem gaussianReal_real_Ioi (m s : ℝ) :
    (gaussianReal m 1).real (Ioi s) = (gaussianReal 0 1).real (Ioi (s - m)) := by
  have hmap : gaussianReal m 1 = (gaussianReal 0 1).map (fun x : ℝ => m + x) := by
    have h := gaussianReal_map_const_add (μ := 0) (v := 1) m
    simpa using h.symm
  have hmeas : Measurable (fun x : ℝ => m + x) := by fun_prop
  rw [hmap]
  have hpre : (fun x : ℝ => m + x) ⁻¹' Ioi s = Ioi (s - m) := by
    ext x
    simp only [mem_preimage, mem_Ioi]
    constructor <;> intro h <;> linarith
  simp only [Measure.real, Measure.map_apply hmeas measurableSet_Ioi, hpre]

private theorem gaussianReal_Ioi_atBot :
    Tendsto (fun u : ℝ => (gaussianReal 0 1).real (Ioi u)) atBot (𝓝 1) := by
  have hunion : (⋃ u : ℝ, Ioi u) = univ := by
    ext x
    simp only [mem_iUnion, mem_Ioi, mem_univ, iff_true]
    exact ⟨x - 1, by linarith⟩
  have hENN : Tendsto (fun u : ℝ => (gaussianReal 0 1) (Ioi u)) atBot
      (𝓝 ((gaussianReal 0 1) univ)) := by
    have h := tendsto_measure_iUnion_atBot (μ := gaussianReal 0 1) (s := Ioi) antitone_Ioi
    have h2 : Tendsto (fun u : ℝ => (gaussianReal 0 1) (Ioi u)) atBot
        (𝓝 ((gaussianReal 0 1) (⋃ u : ℝ, Ioi u))) := h
    rw [hunion] at h2
    exact h2
  rw [measure_univ] at hENN
  have hcont := ENNReal.continuousAt_toReal (x := 1) (by simp)
  have hcomp := hcont.tendsto.comp hENN
  have hfun : (ENNReal.toReal ∘ (fun u : ℝ => (gaussianReal 0 1) (Ioi u)))
      = fun u : ℝ => (gaussianReal 0 1).real (Ioi u) := rfl
  rw [hfun, ENNReal.toReal_one] at hcomp
  exact hcomp

private theorem gaussian_sq_tail_atTop (K : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun nc : ℝ => (gaussianReal (Real.sqrt nc) 1).real {z : ℝ | K < z ^ 2})
      atTop (𝓝 1) := by
  set s := Real.sqrt K with hs
  have hsqK : s ^ 2 = K := Real.sq_sqrt hK
  have hsnn : 0 ≤ s := Real.sqrt_nonneg K
  have hsub : ∀ nc : ℝ, Ioi s ⊆ {z : ℝ | K < z ^ 2} := by
    intro nc z hz
    have hz' : s < z := hz
    change K < z ^ 2
    have h1 : (0 : ℝ) < z - s := sub_pos.mpr hz'
    have hzpos : (0 : ℝ) < z := lt_of_le_of_lt hsnn hz'
    have h2 : (0 : ℝ) < z + s := add_pos_of_pos_of_nonneg hzpos hsnn
    have h3 := mul_pos h1 h2
    have heq : (z - s) * (z + s) = z ^ 2 - K := by rw [← hsqK]; ring
    linarith
  have hmono : ∀ nc : ℝ, (gaussianReal (Real.sqrt nc) 1).real (Ioi s)
      ≤ (gaussianReal (Real.sqrt nc) 1).real {z : ℝ | K < z ^ 2} := by
    intro nc
    exact measureReal_mono (hsub nc)
  have htrans : ∀ nc : ℝ, (gaussianReal (Real.sqrt nc) 1).real (Ioi s)
      = (gaussianReal 0 1).real (Ioi (s - Real.sqrt nc)) := by
    intro nc
    exact gaussianReal_real_Ioi _ _
  have hsqrtlim : Tendsto (fun nc : ℝ => s - Real.sqrt nc) atTop atBot := by
    have hneg : Tendsto (fun nc : ℝ => -Real.sqrt nc) atTop atBot :=
      Filter.tendsto_neg_atTop_atBot.comp Real.tendsto_sqrt_atTop
    have hadd : Tendsto (fun nc : ℝ => s + -Real.sqrt nc) atTop atBot :=
      tendsto_const_nhds.add_atBot hneg
    have heq : (fun nc : ℝ => s + -Real.sqrt nc) = fun nc : ℝ => s - Real.sqrt nc := by
      funext nc
      rw [sub_eq_add_neg]
    rw [heq] at hadd
    exact hadd
  have hlower : Tendsto (fun nc : ℝ => (gaussianReal (Real.sqrt nc) 1).real (Ioi s))
      atTop (𝓝 1) := by
    have hcomp : Tendsto (fun nc : ℝ => (gaussianReal 0 1).real (Ioi (s - Real.sqrt nc)))
        atTop (𝓝 1) :=
      gaussianReal_Ioi_atBot.comp hsqrtlim
    simpa [htrans] using hcomp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds _ _
  · filter_upwards with nc
    exact hmono nc
  · filter_upwards with nc
    exact measureReal_le_one

private theorem chiSquare_real_Iic_zero (d : ℕ) :
    (chiSquareMeasure d).real (Iic 0) = 0 := by
  have hIio : (chiSquareMeasure d) (Iio 0) = 0 := by
    rw [chiSquareMeasure]
    have h := ae_nonneg_gammaMeasure ((d : ℝ) / 2) (1 / 2)
    rw [ae_iff] at h
    have hset : {x : ℝ | ¬ 0 ≤ x} = Iio (0 : ℝ) := by
      ext x
      simp only [mem_ofPred_eq, mem_Iio, not_le]
    rw [hset] at h
    exact h
  have hsing : (chiSquareMeasure d) {0} = 0 := chiSquareMeasure_singleton d 0
  have hunion : Iic (0 : ℝ) = Iio 0 ∪ {0} := by
    ext x
    simp only [mem_Iic, mem_Iio, mem_union, mem_singleton_iff, le_iff_lt_or_eq]
  have hdisj : Disjoint (Iio (0 : ℝ)) ({0} : Set ℝ) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    rw [mem_Iio] at hx1
    rw [mem_singleton_iff] at hx2
    linarith
  have hENN : (chiSquareMeasure d) (Iic 0) = 0 := by
    rw [hunion, measure_union hdisj (measurableSet_singleton 0), hIio, hsing, add_zero]
  have hconv := congrArg ENNReal.toReal hENN
  simpa [Measure.real] using hconv

private theorem chiSquare_Iic_atTop (d : ℕ) [IsProbabilityMeasure (chiSquareMeasure d)] :
    Tendsto (fun M : ℝ => (chiSquareMeasure d).real (Iic M)) atTop (𝓝 1) := by
  have hENN : Tendsto (fun M : ℝ => (chiSquareMeasure d) (Iic M)) atTop
      (𝓝 ((chiSquareMeasure d) univ)) :=
    tendsto_measure_Iic_atTop _
  rw [measure_univ] at hENN
  have hcont := ENNReal.continuousAt_toReal (x := 1) (by simp)
  have hcomp := hcont.tendsto.comp hENN
  have hfun : (ENNReal.toReal ∘ (fun M : ℝ => (chiSquareMeasure d) (Iic M)))
      = fun M : ℝ => (chiSquareMeasure d).real (Iic M) := rfl
  rw [hfun, ENNReal.toReal_one] at hcomp
  exact hcomp

private theorem chiSquare_Ioc_atTop (d : ℕ) [IsProbabilityMeasure (chiSquareMeasure d)] :
    Tendsto (fun M : ℝ => (chiSquareMeasure d).real (Ioc 0 M)) atTop (𝓝 1) := by
  have heq : (fun M : ℝ => (chiSquareMeasure d).real (Ioc 0 M))
      =ᶠ[atTop] (fun M : ℝ => (chiSquareMeasure d).real (Iic M)) := by
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with M hM
    have hunion : Ioc (0 : ℝ) M ∪ Iic 0 = Iic M := by
      ext x
      simp only [mem_union, mem_Ioc, mem_Iic]
      constructor
      · intro h
        rcases h with ⟨h1, h2⟩ | h3
        · exact h2
        · exact le_trans h3 hM
      · intro h
        by_cases hx : x ≤ 0
        · exact Or.inr hx
        · exact Or.inl ⟨lt_of_not_ge hx, h⟩
    have hdisj : Disjoint (Ioc (0 : ℝ) M) (Iic 0) := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      rw [mem_Ioc] at hx1
      rw [mem_Iic] at hx2
      linarith
    have hadd : (chiSquareMeasure d).real (Ioc (0 : ℝ) M ∪ Iic 0)
        = (chiSquareMeasure d).real (Ioc (0 : ℝ) M) + (chiSquareMeasure d).real (Iic 0) :=
      measureReal_union hdisj measurableSet_Iic
    rw [hunion] at hadd
    have h0 := chiSquare_real_Iic_zero d
    rw [h0, add_zero] at hadd
    exact hadd.symm
  exact Filter.Tendsto.congr' heq.symm (chiSquare_Iic_atTop d)

private theorem jointPower_tendsto_atTop (d : ℕ) (hd : 0 < d) (c : ℝ) (hc : 0 < c) :
    Tendsto (fun nc : ℝ => jointPower d hd nc c) atTop (𝓝 1) := by
  have _inst := isProbabilityMeasure_chiSquareMeasure hd
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hF : Measurable
      (fun x : (ℝ × ℝ) × ℝ => ((x.1.1 ^ 2 + x.1.2 ^ 2) / 2) / (x.2 / d)) := by fun_prop
  have core : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ᶠ nc : ℝ in atTop, 1 - ε < jointPower d hd nc c := by
    intro ε hε0 hε1
    have hb : ∀ᶠ M : ℝ in atTop, 1 - ε < (chiSquareMeasure d).real (Ioc 0 M) := by
      have h1ε : (1 : ℝ) - ε < 1 := by linarith
      exact (chiSquare_Ioc_atTop d).eventually (lt_mem_nhds h1ε)
    have hMpos : ∀ᶠ M : ℝ in atTop, (0 : ℝ) < M := Filter.eventually_gt_atTop 0
    obtain ⟨M, hMε, hM0⟩ := (hb.and hMpos).exists
    set K : ℝ := 2 * c * (M / d) with hK
    have hMd : (0 : ℝ) < M / d := div_pos hM0 hdR
    have hK0 : (0 : ℝ) < K := by
      rw [hK]
      positivity
    have hbM : (0 : ℝ) < (chiSquareMeasure d).real (Ioc 0 M) := by
      have hle : (0 : ℝ) ≤ 1 - ε := by linarith
      linarith [hMε, hle]
    have hbound : ∀ nc : ℝ, (gaussianReal (Real.sqrt nc) 1).real {z : ℝ | K < z ^ 2}
        * (chiSquareMeasure d).real (Ioc 0 M) ≤ jointPower d hd nc c := by
      intro nc
      rw [jointPower_eq d hd nc c]
      have hsub : (({z : ℝ | K < z ^ 2} ×ˢ (univ : Set ℝ)) ×ˢ Ioc (0 : ℝ) M)
          ⊆ (fun x : (ℝ × ℝ) × ℝ => ((x.1.1 ^ 2 + x.1.2 ^ 2) / 2) / (x.2 / d)) ⁻¹' Ioi c := by
        intro x hx
        obtain ⟨⟨hA, -⟩, hB⟩ := hx
        have hA' : K < x.1.1 ^ 2 := hA
        rw [mem_Ioc] at hB
        obtain ⟨hv0, hvM⟩ := hB
        change c < ((x.1.1 ^ 2 + x.1.2 ^ 2) / 2) / (x.2 / d)
        have hvd0 : (0 : ℝ) < x.2 / d := div_pos hv0 hdR
        rw [lt_div_iff₀ hvd0]
        have hz2 : (0 : ℝ) ≤ x.1.2 ^ 2 := sq_nonneg _
        have e1 : K / 2 < (x.1.1 ^ 2 + x.1.2 ^ 2) / 2 := by
          rw [div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)]
          linarith
        have e2 : c * (x.2 / d) ≤ c * (M / d) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hc)
          rw [div_le_div_iff_of_pos_right hdR]
          exact hvM
        have e3 : c * (M / d) = K / 2 := by rw [hK]; ring
        linarith
      have hE : (((gaussianReal (Real.sqrt nc) 1).prod (gaussianReal 0 1)).prod
          (chiSquareMeasure d)).real
          ((({z : ℝ | K < z ^ 2} ×ˢ (univ : Set ℝ)) ×ˢ Ioc (0 : ℝ) M))
          = (gaussianReal (Real.sqrt nc) 1).real {z : ℝ | K < z ^ 2}
            * (chiSquareMeasure d).real (Ioc 0 M) := by
        rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, mul_one]
      rw [← hE]
      exact measureReal_mono hsub
    have ha := gaussian_sq_tail_atTop K (le_of_lt hK0)
    have hthresh : (1 - ε) / (chiSquareMeasure d).real (Ioc 0 M) < 1 :=
      (div_lt_one hbM).mpr hMε
    have hev : ∀ᶠ nc : ℝ in atTop, (1 - ε) / (chiSquareMeasure d).real (Ioc 0 M)
        < (gaussianReal (Real.sqrt nc) 1).real {z : ℝ | K < z ^ 2} :=
      ha.eventually (lt_mem_nhds hthresh)
    filter_upwards [hev] with nc hnc
    have hmul : (1 - ε) / (chiSquareMeasure d).real (Ioc 0 M)
        * (chiSquareMeasure d).real (Ioc 0 M) = 1 - ε :=
      div_mul_cancel₀ _ (ne_of_gt hbM)
    calc 1 - ε = (1 - ε) / (chiSquareMeasure d).real (Ioc 0 M)
          * (chiSquareMeasure d).real (Ioc 0 M) := hmul.symm
      _ < (gaussianReal (Real.sqrt nc) 1).real {z : ℝ | K < z ^ 2}
          * (chiSquareMeasure d).real (Ioc 0 M) :=
          mul_lt_mul_of_pos_right hnc hbM
      _ ≤ jointPower d hd nc c := hbound nc
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : (0 : ℝ) < min ε (1 / 2) := lt_min hε (by norm_num)
  have hε1 : min ε (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  filter_upwards [core (min ε (1 / 2)) hε' hε1] with nc hnc
  have hjp1 : jointPower d hd nc c ≤ 1 := by
    rw [jointPower_eq d hd nc c]
    exact measureReal_le_one
  have hdist : dist (jointPower d hd nc c) 1 = 1 - jointPower d hd nc c := by
    rw [dist_eq_norm, Real.norm_eq_abs, abs_of_nonpos (by linarith : jointPower d hd nc c - 1 ≤ 0)]
    ring
  rw [hdist]
  have hmin : min ε (1 / 2) ≤ ε := min_le_left _ _
  linarith

private theorem endpoint_power (n₁ n₂ : ℕ) (δ₁ σ₁ σ₂ c s : ℝ)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : 3 < n₁ + n₂)
    (hδ₁ : δ₁ ≠ 0) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hc : 0 < c) (hs : s ^ 2 = 1) :
    Tendsto (fun ρ => jointPower (n₁ + n₂ - 3) (Nat.sub_pos_of_lt hn)
        (jointNoncentrality n₁ n₂ δ₁ σ₁ σ₂ ρ) c)
      (𝓝[Ioo (-1 : ℝ) 1] s) (𝓝 1) := by
  have hlam := endpoint_div n₁ n₂ δ₁ σ₁ σ₂ s hn₁ hn₂ hδ₁ hσ₁ hσ₂ hs
  have hpow := jointPower_tendsto_atTop (n₁ + n₂ - 3) (Nat.sub_pos_of_lt hn) c hc
  exact hpow.comp hlam

/-- **Power gain from a correlated unaffected trait.** In a backcross or recombinant-inbred
population, take two nonempty genotype groups with total size `n = n₁ + n₂ > 3`, normal traits
within each group, common covariance `covariance σ₁ σ₂ ρ`, and mean difference `(δ₁,0)`.
The exact distributional formulation of the joint two-trait Hotelling test is
`F(2,n-3;λ₂)`, where `λ₂ = (n₁n₂/n) δᵀΣ⁻¹δ`. At zero noncentrality this is the prerequisite
central Snedecor law. With positive standard deviations and `δ₁ ≠ 0`, for `-1 < ρ < 1`,
`λ₂ = (n₁n₂/n) δ₁²/(σ₁²(1-ρ²)) = λ₁/(1-ρ²)`.
The noncentrality diverges and joint rejection probability tends to one as `ρ` approaches
either endpoint from within `(-1,1)`. Sample sizes, degrees of freedom, effect, standard
deviations, and the positive finite rejection threshold stay fixed during both limits.
The sample-size condition ensures a positive denominator degree of freedom; the singular
endpoint covariances are excluded. This is the joint test, rather than the incremental-trait
statistic.

Source: R. Cheng, J. Borevitz and R. W. Doerge, "Selecting informative traits for multivariate
quantitative trait locus mapping helps to gain optimal power", Genetics 195(3) (2013),
683–691, Equations (1)–(2) and Proposition 1, https://doi.org/10.1534/genetics.113.155937. -/
public theorem jointPower_tendsto_one (n₁ n₂ : ℕ) (δ₁ σ₁ σ₂ c : ℝ)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : 3 < n₁ + n₂)
    (hδ₁ : δ₁ ≠ 0) (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hc : 0 < c) :
    let d := n₁ + n₂ - 3
    let hd : 0 < d := Nat.sub_pos_of_lt hn
    let lambda₁ := singleTraitNoncentrality n₁ n₂ δ₁ σ₁
    let lambda₂ := jointNoncentrality n₁ n₂ δ₁ σ₁ σ₂
    (noncentralFMeasure d hd 0 : Measure ℝ) = snedecorFMeasure 2 d ∧
    (∀ ρ ∈ Ioo (-1 : ℝ) 1,
      0 < lambda₂ ρ ∧
      lambda₂ ρ = ((n₁ : ℝ) * n₂ / (n₁ + n₂)) * δ₁ ^ 2 / (σ₁ ^ 2 * (1 - ρ ^ 2)) ∧
      lambda₂ ρ = lambda₁ / (1 - ρ ^ 2)) ∧
    Tendsto lambda₂ (𝓝[Ioo (-1 : ℝ) 1] 1) atTop ∧
    Tendsto lambda₂ (𝓝[Ioo (-1 : ℝ) 1] (-1)) atTop ∧
    Tendsto (fun ρ => jointPower d hd (lambda₂ ρ) c) (𝓝[Ioo (-1 : ℝ) 1] 1) (𝓝 1) ∧
    Tendsto (fun ρ => jointPower d hd (lambda₂ ρ) c) (𝓝[Ioo (-1 : ℝ) 1] (-1)) (𝓝 1)
    := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact central_eq _ _
  · exact interior_forall n₁ n₂ δ₁ σ₁ σ₂ hn₁ hn₂ hδ₁ hσ₁ hσ₂
  · exact endpoint_div n₁ n₂ δ₁ σ₁ σ₂ 1 hn₁ hn₂ hδ₁ hσ₁ hσ₂ (by norm_num)
  · exact endpoint_div n₁ n₂ δ₁ σ₁ σ₂ (-1) hn₁ hn₂ hδ₁ hσ₁ hσ₂ (by norm_num)
  · exact endpoint_power n₁ n₂ δ₁ σ₁ σ₂ c 1 hn₁ hn₂ hn hδ₁ hσ₁ hσ₂ hc (by norm_num)
  · exact endpoint_power n₁ n₂ δ₁ σ₁ σ₂ c (-1) hn₁ hn₂ hn hδ₁ hσ₁ hσ₂ hc (by norm_num)

end WantedExt.Biology.CorrelatedUnaffectedTraitPowerWanted
