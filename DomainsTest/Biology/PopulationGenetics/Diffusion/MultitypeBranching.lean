/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.MultitypeBranching
public import MathlibExt.Probability.BranchingProcess.FellerDiffusion
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Tests for neutral multitype branching diffusions

* `mutationRateMatrix θ P` is a rate matrix for `θ ≥ 0` and stochastic `P`, and a stationary
  distribution of `P` is a null left vector of it.
* The generator sends a coordinate `x ↦ x_k` to the mean drift `α x_k + ∑ⱼ γⱼₖ xⱼ`, and constants
  to `0`; for one type without mutation it acts on exponentials as Feller's branching diffusion
  with diffusion coefficient `1/2` and growth rate `α` (compare
  `MathlibExt.Probability.FellerBranchingDiffusion.hasPointwiseGenerator_exp_neg_mul`).
* `survivalLaplace` discards the mass of the extinct population.
* Non-vacuity of `IsLawFamily`: the point mass at `0` for the extinct population, and, for one
  type, the laws of Feller's branching diffusion (`FellerBranchingDiffusion.transitionKernel`)
  started at any `x ≥ 0`, for any `α` and the mutation rate matrix `0`.
* The Yaglom limit for one type and `α = -1/2`: the Laplace transform given survival of the Feller
  laws tends to `1 / (1 + φ)`, that of the exponential law of mean `1` (Burden and Griffiths 2023,
  Eq. (11) as numbered in arXiv:2107.13197v3, with `|α| = 1/2`). With `d = 1`, `P = 1`, `π = 1`
  and `x₀ = 1`, every hypothesis of `quasiStationaryLaplace_firstOrder` then holds, and so does its
  conclusion.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Filter Topology Set
open scoped NNReal ENNReal

namespace DomainsTest.Biology.PopulationGenetics.Diffusion.MultitypeBranching

open Domains.Biology.PopulationGenetics.Diffusion.MultitypeBranching

/-! ### The mutation rate matrix -/

/-- For a stochastic `P`, the rows of `½ θ (P - 1)` sum to `0`. -/
theorem sum_mutationRateMatrix {d : ℕ} (θ : ℝ) {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : P ∈ rowStochastic ℝ (Fin d)) (i : Fin d) :
    ∑ j, mutationRateMatrix θ P i j = 0 := by
  have h : ∀ j, mutationRateMatrix θ P i j = θ / 2 * (P i j - if i = j then 1 else 0) :=
    fun j => by simp [mutationRateMatrix, Matrix.one_apply]
  simp only [h, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_row_of_mem_rowStochastic hP i,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_self, mul_zero]

/-- For `θ ≥ 0` and a nonnegative `P`, the off-diagonal entries of `½ θ (P - 1)` are
nonnegative. -/
theorem mutationRateMatrix_nonneg {d : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) {P : Matrix (Fin d) (Fin d) ℝ}
    (hP : ∀ i j, 0 ≤ P i j) {i j : Fin d} (hij : i ≠ j) :
    0 ≤ mutationRateMatrix θ P i j := by
  have h : mutationRateMatrix θ P i j = θ / 2 * P i j := by
    simp [mutationRateMatrix, one_apply_ne hij]
  rw [h]
  exact mul_nonneg (by linarith) (hP i j)

/-- A stationary vector of `P` is a null left vector of `½ θ (P - 1)`: `π γ = 0`. -/
theorem vecMul_mutationRateMatrix {d : ℕ} (θ : ℝ) {P : Matrix (Fin d) (Fin d) ℝ}
    {π : Fin d → ℝ} (hπ : π ᵥ* P = π) :
    π ᵥ* mutationRateMatrix θ P = 0 := by
  rw [mutationRateMatrix, vecMul_smul, vecMul_sub, hπ, vecMul_one, sub_self, smul_zero]

/-- The mutation rate matrix of `P = 1` is `0`. -/
theorem mutationRateMatrix_one {d : ℕ} (θ : ℝ) :
    mutationRateMatrix θ (1 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [mutationRateMatrix]

/-! ### The generator -/

/-- The generator sends the coordinate `x ↦ x_k` to the mean drift `α x_k + ∑ⱼ γⱼₖ xⱼ` of type
`k`: mass of type `j` turns into type `k` at rate `γⱼₖ`. -/
theorem generator_coord {d : ℕ} (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ) (k : Fin d)
    (x : Fin d → ℝ) :
    generator α γ (fun y => y k) x = α * x k + ∑ j, γ j k * x j := by
  have h1 : ∀ i, deriv (fun s => Function.update x i s k) = fun _ => if k = i then 1 else 0 := by
    intro i
    funext s
    by_cases h : k = i
    · subst h
      simp
    · simp [h]
  simp only [generator, h1, deriv_const', mul_zero, Finset.sum_const_zero, mul_ite, mul_one,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, zero_add]
  rw [Finset.sum_comm]
  simp

/-- The generator sends constants to `0`. -/
theorem generator_const {d : ℕ} (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ) (c : ℝ)
    (x : Fin d → ℝ) :
    generator α γ (fun _ => c) x = 0 := by
  simp [generator]

/-- For one type without mutation, the generator acts on `y ↦ e^{-u y}` as that of Feller's
branching diffusion with diffusion coefficient `1/2` and growth rate `α`: it gives
`x ψ(u) e^{-u x}`, `ψ(u) = u² / 2 - α u` (compare
`MathlibExt.Probability.FellerBranchingDiffusion.hasPointwiseGenerator_exp_neg_mul`). -/
theorem generator_laplaceTest_one (α u : ℝ) (x : Fin 1 → ℝ) :
    generator α 0 (laplaceTest fun _ => u) x =
      x 0 * (1 / 2 * u ^ 2 - α * u) * Real.exp (-(u * x 0)) := by
  rw [generator_laplaceTest]
  simp only [laplaceTest, branchingMechanism, dotProduct, Fin.sum_univ_one, mulVec,
    Matrix.zero_apply, zero_mul, sub_zero]
  ring

/-! ### Conditioning on survival -/

/-- For every `φ` and every surviving state `y` (`∑ᵢ yᵢ > 0`), the Laplace transform at `φ` given
survival of the point mass at `y` is `e^{-φ·y}`. -/
theorem survivalLaplace_dirac {d : ℕ} {y : Fin d → ℝ} (hy : 0 < ∑ i, y i) (φ : Fin d → ℝ) :
    survivalLaplace (Measure.dirac y) φ = laplaceTest φ y := by
  have hs : MeasurableSet {x : Fin d → ℝ | 0 < ∑ i, x i} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hy' : y ∈ {x : Fin d → ℝ | 0 < ∑ i, x i} := hy
  rw [survivalLaplace, ProbabilityTheory.cond, restrict_dirac' hs]
  simp only [hy', ↓reduceIte, Measure.dirac_apply' _ hs, Set.indicator_of_mem hy', Pi.one_apply,
    inv_one, one_smul, integral_dirac]

/-- The mass of extinct populations is discarded: for `p, q ∈ [0, ∞]` with `0 < q < ∞`, every `φ`
and every surviving state `y` (`∑ᵢ yᵢ > 0`), the Laplace transform at `φ` of `p δ₀ + q δ_y` given
survival is `e^{-φ·y}`. -/
theorem survivalLaplace_add_dirac_zero {d : ℕ} (p : ℝ≥0∞) {q : ℝ≥0∞} (hq₀ : q ≠ 0)
    (hq : q ≠ ∞) {y : Fin d → ℝ} (hy : 0 < ∑ i, y i) (φ : Fin d → ℝ) :
    survivalLaplace (p • Measure.dirac 0 + q • Measure.dirac y) φ = laplaceTest φ y := by
  have hs : MeasurableSet {x : Fin d → ℝ | 0 < ∑ i, x i} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hy' : y ∈ {x : Fin d → ℝ | 0 < ∑ i, x i} := hy
  have h0 : (0 : Fin d → ℝ) ∉ {x : Fin d → ℝ | 0 < ∑ i, x i} := by simp
  have hcond : (p • Measure.dirac (0 : Fin d → ℝ) + q • Measure.dirac y)[|{x | 0 < ∑ i, x i}] =
      Measure.dirac y := by
    have hmass : (p • Measure.dirac (0 : Fin d → ℝ) + q • Measure.dirac y)
        {x | 0 < ∑ i, x i} = q := by
      simp [Measure.dirac_apply' _ hs, Set.indicator_of_mem hy']
    rw [ProbabilityTheory.cond, hmass, Measure.restrict_add, Measure.restrict_smul,
      Measure.restrict_smul, restrict_dirac' hs, restrict_dirac' hs]
    simp only [h0, hy', ↓reduceIte, smul_zero, zero_add, smul_smul,
      ENNReal.inv_mul_cancel hq₀ hq, one_smul]
  rw [survivalLaplace, hcond, integral_dirac]

/-- With no surviving mass the conditioned law is `0`, and so is the Laplace transform. -/
theorem survivalLaplace_dirac_zero {d : ℕ} (φ : Fin d → ℝ) :
    survivalLaplace (Measure.dirac 0) φ = 0 := by
  have hs : MeasurableSet {x : Fin d → ℝ | 0 < ∑ i, x i} :=
    measurableSet_lt measurable_const (by fun_prop)
  have h0 : (0 : Fin d → ℝ) ∉ {x : Fin d → ℝ | 0 < ∑ i, x i} := by simp
  rw [survivalLaplace, ProbabilityTheory.cond, restrict_dirac' hs]
  simp only [h0, ↓reduceIte, smul_zero, integral_zero_measure]

/-! ### Non-vacuity of `IsLawFamily` -/

/-- **Witness (extinct population).** For every `α` and `γ`, the point mass at `0` at all times is
a law family started at `0`. -/
theorem isLawFamily_zero {d : ℕ} (α : ℝ) (γ : Matrix (Fin d) (Fin d) ℝ) :
    IsLawFamily α γ 0 fun _ => Measure.dirac 0 where
  isProbabilityMeasure _ _ := inferInstance
  ae_nonneg _ _ := by simp
  initial := rfl
  hasDerivWithinAt φ _ t _ := by
    simp only [integral_dirac, generator_laplaceTest, zero_dotProduct, zero_mul]
    exact hasDerivWithinAt_const _ _ _

/-! ### Non-vacuity for one type: Feller's branching diffusion -/

section Feller

open MathlibExt.Probability.FellerBranchingDiffusion

/-- A size `y ≥ 0` as the state of a population of one type. -/
def embOne (y : ℝ≥0) : Fin 1 → ℝ := fun _ => (y : ℝ)

theorem measurable_embOne : Measurable embOne :=
  Measurable.of_eval fun _ => measurable_coe_nnreal_real

/-- The laws, as states of one type, of Feller's branching diffusion with diffusion coefficient
`1/2` and growth rate `α` started at `x` (`FellerBranchingDiffusion.transitionKernel`). -/
noncomputable def fellerLaws (α : ℝ) (x : ℝ≥0) (t : ℝ) : Measure (Fin 1 → ℝ) :=
  (transitionKernel (1 / 2) α t x).map embOne

theorem hasDerivAt_growth (r t : ℝ) :
    HasDerivAt (fun t => growth r t) (Real.exp (r * t)) t := by
  by_cases hr : r = 0
  · subst hr
    have h : (fun t => growth 0 t) = fun t => t := funext fun t => by simp [growth]
    rw [h]
    simpa using hasDerivAt_id' t
  · have h := (((hasDerivAt_id' t).const_mul r).exp.sub_const 1).div_const r
    simp only [growth, hr, ↓reduceIte]
    convert h using 1
    field_simp

theorem mul_growth (r t : ℝ) : r * growth r t = Real.exp (r * t) - 1 := by
  by_cases hr : r = 0
  · subst hr
    simp [growth]
  · simp only [growth, hr, ↓reduceIte]
    field_simp

theorem growth_nonneg (r : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ growth r t := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  · exact (growth_pos r ht).le

theorem one_add_half_mul_growth_pos (α : ℝ) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) :
    0 < 1 + 1 / 2 * u * growth α t := by
  have := growth_nonneg α ht
  positivity

/-- For every `α`, `t` and `u` with `1 + u g_t / 2 ≠ 0`, `u ↦ v_t(u)` has derivative
`e^{α t} / (1 + u g_t / 2)²` at `u`, where `v_t(u) = laplaceExponent (1 / 2) α t u` and
`g_t = growth α t`. -/
theorem hasDerivAt_laplaceExponent_right (α t u : ℝ) (hD : 1 + 1 / 2 * u * growth α t ≠ 0) :
    HasDerivAt (fun u => laplaceExponent (1 / 2) α t u)
      (Real.exp (α * t) / (1 + 1 / 2 * u * growth α t) ^ 2) u := by
  have hnum : HasDerivAt (fun u => u * Real.exp (α * t)) (1 * Real.exp (α * t)) u :=
    (hasDerivAt_id u).mul_const (Real.exp (α * t))
  have hden : HasDerivAt (fun u => 1 + 1 / 2 * u * growth α t) (1 / 2 * 1 * growth α t) u :=
    (((hasDerivAt_id u).const_mul (1 / 2)).mul_const (growth α t)).const_add 1
  have h := hnum.div hden hD
  unfold laplaceExponent
  convert h using 1
  congr 1
  ring

/-- For every `α`, `t` and `u` with `1 + u g_t / 2 ≠ 0`, `t ↦ v_t(u)` has derivative
`u e^{α t} (α - u / 2) / (1 + u g_t / 2)²` at `t`, which is `-ψ(u)` times the derivative in `u`,
`ψ(u) = u² / 2 - α u`; here `v_t(u) = laplaceExponent (1 / 2) α t u` and `g_t = growth α t`. -/
theorem hasDerivAt_laplaceExponent_left (α t u : ℝ) (hD : 1 + 1 / 2 * u * growth α t ≠ 0) :
    HasDerivAt (fun t => laplaceExponent (1 / 2) α t u)
      (u * Real.exp (α * t) * (α - u / 2) / (1 + 1 / 2 * u * growth α t) ^ 2) t := by
  have hnum : HasDerivAt (fun t => u * Real.exp (α * t)) (u * (Real.exp (α * t) * (α * 1))) t :=
    ((hasDerivAt_id t).const_mul α).exp.const_mul u
  have hden : HasDerivAt (fun t => 1 + 1 / 2 * u * growth α t)
      (1 / 2 * u * Real.exp (α * t)) t :=
    ((hasDerivAt_growth α t).const_mul (1 / 2 * u)).const_add 1
  have h := hnum.div hden hD
  unfold laplaceExponent
  convert h using 1
  congr 1
  linear_combination (-(1 / 2) * u ^ 2 * Real.exp (α * t)) * mul_growth α t

theorem mul_exp_neg_mul_le {c : ℝ} (hc : 0 < c) (y : ℝ) :
    y * Real.exp (-(c * y)) ≤ 1 / c := by
  have h := Real.add_one_le_exp (c * y)
  have he : 0 < Real.exp (c * y) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ he hc]
  nlinarith

/-- The first moment against `e^{-u y}` of the Feller kernel: for `t ≥ 0` and `u > 0`,
`∫ y e^{-u y} κ_t(x)(dy) = x ∂ᵤv_t(u) e^{-x v_t(u)}`, the derivative in `u` of
`-∫ e^{-u y} κ_t(x)(dy) = -e^{-x v_t(u)}`. -/
theorem integral_mul_exp_neg_mul_transitionKernel (α : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ≥0)
    {u : ℝ} (hu : 0 < u) :
    ∫ y, (y : ℝ) * Real.exp (-(u * y)) ∂(transitionKernel (1 / 2) α t x) =
      x * (Real.exp (α * t) / (1 + 1 / 2 * u * growth α t) ^ 2) *
        Real.exp (-(x * laplaceExponent (1 / 2) α t u)) := by
  have hprob := isProbabilityMeasure_transitionKernel (b := 1 / 2) (by norm_num) α t x
  have hD := one_add_half_mul_growth_pos α ht hu.le
  have hs : Ioi (u / 2) ∈ 𝓝 u := Ioi_mem_nhds (by linarith)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := transitionKernel (1 / 2) α t x) (bound := fun _ => 2 / u)
    (F := fun v (y : ℝ≥0) => Real.exp (-(v * y)))
    (F' := fun v (y : ℝ≥0) => -((y : ℝ) * Real.exp (-(v * y)))) hs
    (Eventually.of_forall fun v => (by fun_prop :
      Continuous fun y : ℝ≥0 => Real.exp (-(v * y))).aestronglyMeasurable)
    ((integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous fun y : ℝ≥0 =>
      Real.exp (-(u * y))).aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hu.le (NNReal.coe_nonneg y)))))
    ((by fun_prop : Continuous fun y : ℝ≥0 =>
      -((y : ℝ) * Real.exp (-(u * y)))).aestronglyMeasurable)
    (ae_of_all _ fun y v hv => by
      have hv : u / 2 < v := hv
      have hy := NNReal.coe_nonneg y
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg hy (Real.exp_pos _).le)]
      calc (y : ℝ) * Real.exp (-(v * y)) ≤ y * Real.exp (-(u / 2 * y)) := by
            gcongr
        _ ≤ 1 / (u / 2) := mul_exp_neg_mul_le (by linarith) y
        _ = 2 / u := by field_simp)
    (integrable_const _)
    (ae_of_all _ fun y v _ => by
      have h := ((hasDerivAt_id' v).mul_const (y : ℝ)).neg.exp
      simp only [Pi.neg_apply] at h
      convert h using 1
      ring)
  have hG : HasDerivAt (fun v => Real.exp (-(x * laplaceExponent (1 / 2) α t v)))
      (Real.exp (-(x * laplaceExponent (1 / 2) α t u)) *
        -(x * (Real.exp (α * t) / (1 + 1 / 2 * u * growth α t) ^ 2))) u :=
    (((hasDerivAt_laplaceExponent_right α t u hD.ne').const_mul (x : ℝ)).neg).exp
  have heq : (fun v => ∫ y, Real.exp (-(v * y)) ∂(transitionKernel (1 / 2) α t x)) =ᶠ[𝓝 u]
      fun v => Real.exp (-(x * laplaceExponent (1 / 2) α t v)) := by
    filter_upwards [Ioi_mem_nhds hu] with v hv
    exact integral_exp_neg_mul_transitionKernel (by norm_num) ht x (le_of_lt hv)
  have h := key.2.unique (hG.congr_of_eventuallyEq heq)
  rw [integral_neg] at h
  linear_combination -h

/-- **Witness (one type).** For one type, any growth rate `α` and the mutation rate matrix `0`,
the laws of Feller's branching diffusion with diffusion coefficient `1/2` and growth rate `α`
started at `x ≥ 0` form a law family. -/
theorem isLawFamily_fellerLaws (α : ℝ) (x : ℝ≥0) :
    IsLawFamily α (0 : Matrix (Fin 1) (Fin 1) ℝ) (embOne x) (fellerLaws α x) where
  isProbabilityMeasure t _ := by
    have := isProbabilityMeasure_transitionKernel (b := 1 / 2) (by norm_num) α t x
    exact (Measure.isProbabilityMeasure_map_iff measurable_embOne.aemeasurable).2 this
  ae_nonneg t _ := by
    have hm : MeasurableSet {y : Fin 1 → ℝ | ∀ i, 0 ≤ y i} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
    rw [fellerLaws, ae_map_iff measurable_embOne.aemeasurable hm]
    exact ae_of_all _ fun y _ => NNReal.coe_nonneg y
  initial := by
    simp [fellerLaws, transitionKernel, Measure.map_dirac' measurable_embOne]
  hasDerivWithinAt φ hφ t ht := by
    have hu : 0 < φ 0 := hφ 0
    have hD := one_add_half_mul_growth_pos α ht hu.le
    have hfun : generator α 0 (laplaceTest φ) =
        fun y => (y ⬝ᵥ branchingMechanism α 0 φ) * laplaceTest φ y :=
      funext (generator_laplaceTest α 0 φ)
    have hcont : Continuous (generator α 0 (laplaceTest φ)) := by
      rw [hfun]
      simp only [laplaceTest, dotProduct]
      fun_prop
    have hlap : ∀ s, 0 ≤ s → ∫ y, laplaceTest φ y ∂(fellerLaws α x s) =
        Real.exp (-(x * laplaceExponent (1 / 2) α s (φ 0))) := by
      intro s hs
      have hc : Continuous (laplaceTest φ) := by
        unfold laplaceTest
        simp only [dotProduct]
        fun_prop
      rw [fellerLaws, integral_map measurable_embOne.aemeasurable hc.aestronglyMeasurable]
      simp only [laplaceTest, embOne, dotProduct, Fin.sum_univ_one]
      exact integral_exp_neg_mul_transitionKernel (by norm_num) hs x hu.le
    have hgen : ∫ y, generator α 0 (laplaceTest φ) y ∂(fellerLaws α x t) =
        (1 / 2 * φ 0 ^ 2 - α * φ 0) *
          ∫ y, (y : ℝ) * Real.exp (-(φ 0 * y)) ∂(transitionKernel (1 / 2) α t x) := by
      rw [fellerLaws, integral_map measurable_embOne.aemeasurable hcont.aestronglyMeasurable,
        ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [generator_laplaceTest]
      simp only [laplaceTest, branchingMechanism, dotProduct, embOne, Fin.sum_univ_one, mulVec,
        Matrix.zero_apply, zero_mul, sub_zero]
      ring
    rw [hgen, integral_mul_exp_neg_mul_transitionKernel α ht x hu]
    have hderiv := (((hasDerivAt_laplaceExponent_left α t (φ 0) hD.ne').const_mul
      (x : ℝ)).neg).exp
    simp only [Pi.neg_apply] at hderiv
    refine (hderiv.hasDerivWithinAt.congr (fun s hs => hlap s hs) (hlap t ht)).congr_deriv ?_
    field_simp
    ring

/-- With `d = 1`, `P = 1`, `π = 1` and `x₀ = 1`, the Feller laws satisfy every hypothesis of
`quasiStationaryLaplace_firstOrder` on the laws, for every `θ`. -/
theorem quasiStationary_hypotheses_one :
    (1 : Matrix (Fin 1) (Fin 1) ℝ) ∈ rowStochastic ℝ (Fin 1) ∧
      (1 : Matrix (Fin 1) (Fin 1) ℝ).IsIrreducible ∧
      (∀ i, 0 ≤ (1 : Fin 1 → ℝ) i) ∧ ∑ i, (1 : Fin 1 → ℝ) i = 1 ∧
      (1 : Fin 1 → ℝ) ᵥ* (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 ∧
      (∀ i, 0 ≤ embOne 1 i) ∧ ∑ i, embOne 1 i = 1 ∧
      ∀ θ, IsLawFamily (-1 / 2) (mutationRateMatrix θ 1) (embOne 1) (fellerLaws (-1 / 2) 1) := by
  refine ⟨one_mem _, ?_, fun _ => zero_le_one, by simp, vecMul_one _, fun _ => by simp [embOne],
    by simp [embOne], fun θ => ?_⟩
  · rw [isIrreducible_iff_exists_pow_pos (fun i j => by fin_cases i; fin_cases j; simp)]
    intro i j
    exact ⟨1, one_pos, by fin_cases i; fin_cases j; simp⟩
  · rw [mutationRateMatrix_one]
    exact isLawFamily_fellerLaws (-1 / 2) 1

/-! ### The Yaglom limit for one type

For one type and `α = -1/2`, the law of Feller's branching diffusion given survival tends to the
exponential law of mean `1`, the single-type quasi-stationary law of Burden and Griffiths (2023,
Eq. (11) as numbered in arXiv:2107.13197v3, with `|α| = 1/2`): `survivalLaplace` tends to
`1 / (1 + φ)`, the `d = 1` case of `quasiStationaryLaplace_firstOrder`. -/

-- `(1 - e^{-c}) / c → 1` along `c → 0⁺`.
theorem tendsto_one_sub_exp_neg_div {l : Filter ℝ} {c : ℝ → ℝ} (hc : Tendsto c l (𝓝 0))
    (hc0 : ∀ᶠ t in l, 0 < c t) :
    Tendsto (fun t => (1 - Real.exp (-c t)) / c t) l (𝓝 1) := by
  have hneg : Tendsto (fun t => -c t) l (𝓝[<] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using hc.neg, hc0.mono fun t h => neg_lt_zero.2 h⟩
  have h := ((Real.hasDerivAt_exp 0).tendsto_slope_zero_left).comp hneg
  rw [Real.exp_zero] at h
  refine h.congr' (hc0.mono fun t ht => ?_)
  simp only [Function.comp, zero_add, smul_eq_mul]
  field_simp
  ring

-- If `a, b → 0⁺` and `a / b → L`, then `(e^{-a} - e^{-b}) / (1 - e^{-b}) → 1 - L`.
theorem tendsto_exp_neg_sub_div {l : Filter ℝ} {a b : ℝ → ℝ} {L : ℝ}
    (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0)) (ha0 : ∀ᶠ t in l, 0 < a t)
    (hb0 : ∀ᶠ t in l, 0 < b t) (hab : Tendsto (fun t => a t / b t) l (𝓝 L)) :
    Tendsto (fun t => (Real.exp (-a t) - Real.exp (-b t)) / (1 - Real.exp (-b t))) l
      (𝓝 (1 - L)) := by
  have hlim := ((tendsto_one_sub_exp_neg_div ha ha0).mul hab).div
    (tendsto_one_sub_exp_neg_div hb hb0) one_ne_zero
  rw [Pi.div_def] at hlim
  have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
  simp only [one_mul, div_one] at h2
  refine h2.congr' ?_
  filter_upwards [ha0, hb0] with t hat hbt
  have h1 : Real.exp (-b t) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have h1' : 1 - Real.exp (-b t) ≠ 0 := by linarith
  field_simp
  ring

theorem gammaMeasure_Iic_zero (a r : ℝ) : gammaMeasure a r (Set.Iic 0) = 0 := by
  rw [gammaMeasure, withDensity_apply _ measurableSet_Iic, ← setLIntegral_congr Iio_ae_eq_Iic,
    setLIntegral_congr_fun₀ measurableSet_Iio.nullMeasurableSet
      (g := fun _ => 0) (fun z hz => gammaPDF_of_neg hz)]
  simp

/-- For every `b`, `r`, `t > 0` and `x ≥ 0`, the Feller kernel charges `0` (extinction by time `t`)
with mass `e^{-(m_t x)⁺}`, where `(m_t x)⁺ = max (m_t x) 0` is the Poisson mean of the kernel's
number of surviving families (`m_t = clusterMean b r t`; `m_t x ≥ 0` when `b > 0`): the probability
of no surviving family. -/
theorem transitionKernel_singleton_zero {b r t : ℝ} (ht : 0 < t) (x : ℝ≥0) :
    transitionKernel b r t x {0} =
      ENNReal.ofReal (Real.exp (-((clusterMean b r t * x).toNNReal : ℝ))) := by
  simp only [transitionKernel, ht, ↓reduceIte]
  rw [Measure.bind_apply (measurableSet_singleton 0) (measurable_of_countable _).aemeasurable,
    lintegral_countable', tsum_eq_single 0]
  · simp [erlang, poissonMeasure_singleton]
  · intro k hk
    have h : erlang k (clusterRate b r t) {0} = 0 := by
      simp only [erlang, hk, ↓reduceIte]
      rw [Measure.map_apply (by fun_prop) (measurableSet_singleton 0)]
      have hpre : Real.toNNReal ⁻¹' {0} = Set.Iic (0 : ℝ) := by
        ext z
        simp
      rw [hpre]
      exact gammaMeasure_Iic_zero _ _
    simp [h]

/-- For every `α`, `t ≥ 0`, `x ≥ 0` and `φ` with `φ₀ ≥ 0`, the Laplace transform at `φ` given
survival of the Feller laws is `(e^{-x v_t(φ₀)} - p_t) / (1 - p_t)`, with `p_t = κ_t(x)({0})` the
extinction probability by time `t` and `v_t = laplaceExponent (1 / 2) α t`. -/
theorem survivalLaplace_fellerLaws (α : ℝ) {t : ℝ} (ht : 0 ≤ t) (x : ℝ≥0) (φ : Fin 1 → ℝ)
    (hφ : 0 ≤ φ 0) :
    survivalLaplace (fellerLaws α x t) φ =
      (Real.exp (-(x * laplaceExponent (1 / 2) α t (φ 0))) -
          (transitionKernel (1 / 2) α t x).real {0}) /
        (1 - (transitionKernel (1 / 2) α t x).real {0}) := by
  have hprob := isProbabilityMeasure_transitionKernel (b := 1 / 2) (by norm_num) α t x
  set κ := transitionKernel (1 / 2) α t x
  have hS : MeasurableSet {z : Fin 1 → ℝ | 0 < ∑ i, z i} :=
    measurableSet_lt measurable_const (by fun_prop)
  have hpre : embOne ⁻¹' {z : Fin 1 → ℝ | 0 < ∑ i, z i} = {0}ᶜ := by
    ext y
    simp [embOne, pos_iff_ne_zero]
  have hc : Continuous (laplaceTest φ) := by
    unfold laplaceTest
    simp only [dotProduct]
    fun_prop
  have hint : Integrable (fun y : ℝ≥0 => Real.exp (-(φ 0 * y))) κ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous fun y : ℝ≥0 =>
      Real.exp (-(φ 0 * y))).aestronglyMeasurable (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hφ (NNReal.coe_nonneg y))))
  rw [survivalLaplace, fellerLaws, ProbabilityTheory.cond, Measure.map_apply measurable_embOne hS,
    Measure.restrict_map measurable_embOne hS, integral_smul_measure,
    integral_map measurable_embOne.aemeasurable hc.aestronglyMeasurable, hpre]
  simp only [laplaceTest, embOne, dotProduct, Fin.sum_univ_one]
  rw [setIntegral_compl (measurableSet_singleton 0) hint, integral_singleton,
    integral_exp_neg_mul_transitionKernel (by norm_num) ht x hφ, ENNReal.toReal_inv,
    ← measureReal_def, probReal_compl_eq_one_sub (measurableSet_singleton 0)]
  simp only [NNReal.coe_zero, mul_zero, neg_zero, Real.exp_zero, smul_eq_mul, mul_one]
  ring

/-- **The Yaglom limit for one type.** For `α = -1/2`, started at `1`, the Laplace transform at
`φ > 0` of the Feller laws given survival tends to `1 / (1 + φ)`, that of the exponential law of
mean `1`. -/
theorem tendsto_survivalLaplace_fellerLaws (φ : Fin 1 → ℝ) (hφ : 0 < φ 0) :
    Tendsto (fun t => survivalLaplace (fellerLaws (-1 / 2) 1 t) φ) atTop
      (𝓝 (1 / (1 + φ 0))) := by
  set u := φ 0 with hu_def
  -- `E t = e^{-t/2}` and the growth `g_t = 2 (1 - E t)`.
  have hE : Tendsto (fun t : ℝ => Real.exp (-1 / 2 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hg : ∀ t, growth (-1 / 2) t = 2 * (1 - Real.exp (-1 / 2 * t)) := by
    intro t
    simp only [growth, show (-1 / 2 : ℝ) ≠ 0 by norm_num, ↓reduceIte]
    ring
  have hEpos : ∀ t, 0 < Real.exp (-1 / 2 * t) := fun t => Real.exp_pos _
  have hElt : ∀ t, 0 < t → Real.exp (-1 / 2 * t) < 1 := fun t ht =>
    Real.exp_lt_one_iff.2 (by linarith)
  -- `a t = v_t(u)` and `b t = m_t`.
  have ha_eq : ∀ t, laplaceExponent (1 / 2) (-1 / 2) t u =
      u * Real.exp (-1 / 2 * t) / (1 + u * (1 - Real.exp (-1 / 2 * t))) := by
    intro t
    rw [laplaceExponent, hg]
    ring_nf
  have hb_eq : ∀ t, clusterMean (1 / 2) (-1 / 2) t =
      Real.exp (-1 / 2 * t) / (1 - Real.exp (-1 / 2 * t)) := by
    intro t
    rw [clusterMean, hg]
    ring_nf
  have hEt : Tendsto (fun t : ℝ => 1 - Real.exp (-1 / 2 * t)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hE
  have ha : Tendsto (fun t => laplaceExponent (1 / 2) (-1 / 2) t u) atTop (𝓝 0) := by
    simp only [ha_eq]
    have := (hE.const_mul u).div ((hEt.const_mul u).const_add 1) (by positivity)
    rw [Pi.div_def] at this
    simpa using this
  have hb : Tendsto (fun t => clusterMean (1 / 2) (-1 / 2) t) atTop (𝓝 0) := by
    simp only [hb_eq]
    have := hE.div hEt one_ne_zero
    rw [Pi.div_def] at this
    simpa using this
  have ha0 : ∀ᶠ t in atTop, 0 < laplaceExponent (1 / 2) (-1 / 2) t u := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [ha_eq]
    have := hElt t ht
    have := hEpos t
    have : 0 < 1 - Real.exp (-1 / 2 * t) := by linarith
    positivity
  have hb0 : ∀ᶠ t in atTop, 0 < clusterMean (1 / 2) (-1 / 2) t := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [hb_eq]
    have := hElt t ht
    have := hEpos t
    have : 0 < 1 - Real.exp (-1 / 2 * t) := by linarith
    positivity
  have hab : Tendsto (fun t => laplaceExponent (1 / 2) (-1 / 2) t u /
      clusterMean (1 / 2) (-1 / 2) t) atTop (𝓝 (u / (1 + u))) := by
    have h := (hEt.const_mul u).div ((hEt.const_mul u).const_add 1) (by positivity)
    rw [Pi.div_def] at h
    simp only [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [ha_eq, hb_eq]
    have := hElt t ht
    have := hEpos t
    have : 0 < 1 - Real.exp (-1 / 2 * t) := by linarith
    have : 0 < 1 + u * (1 - Real.exp (-1 / 2 * t)) := by positivity
    field_simp
  have key := tendsto_exp_neg_sub_div ha hb ha0 hb0 hab
  have h1 : 1 - u / (1 + u) = 1 / (1 + u) := by
    field_simp
    ring
  rw [h1] at key
  refine key.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hb0] with t ht hbt
  rw [survivalLaplace_fellerLaws (-1 / 2) ht.le 1 φ hφ.le, measureReal_def,
    transitionKernel_singleton_zero ht, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  simp only [NNReal.coe_one, mul_one, one_mul, Real.coe_toNNReal _ hbt.le, hu_def]

/-- With `d = 1`, `P = 1`, `π = 1` and `x₀ = 1`, the limit `ζ(θ) = 1 / (1 + φ)` of
`tendsto_survivalLaplace_fellerLaws` meets the conclusion of `quasiStationaryLaplace_firstOrder`
exactly: its first-order term vanishes. -/
theorem quasiStationary_conclusion_one (φ : Fin 1 → ℝ) :
    (fun θ : ℝ => 1 / (1 + φ 0) - (∑ i, (1 : Fin 1 → ℝ) i / (1 + φ i) -
        θ * ∑ i, ∑ j, (1 : Fin 1 → ℝ) j * (1 : Matrix (Fin 1) (Fin 1) ℝ) j i * (1 + φ i) *
          (1 / (1 + φ j) - 1 / (1 + φ i)) ^ 2 * (Real.log (1 + φ i) / φ i))) =o[𝓝[>] 0]
      fun θ => θ := by
  have h : (fun θ : ℝ => 1 / (1 + φ 0) - (∑ i, (1 : Fin 1 → ℝ) i / (1 + φ i) -
      θ * ∑ i, ∑ j, (1 : Fin 1 → ℝ) j * (1 : Matrix (Fin 1) (Fin 1) ℝ) j i * (1 + φ i) *
        (1 / (1 + φ j) - 1 / (1 + φ i)) ^ 2 * (Real.log (1 + φ i) / φ i))) = fun _ => 0 := by
    funext θ
    simp
  rw [h]
  exact Asymptotics.isLittleO_zero _ _

end Feller

end DomainsTest.Biology.PopulationGenetics.Diffusion.MultitypeBranching
