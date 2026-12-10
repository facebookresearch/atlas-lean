/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Distributions.Gaussian.CharFun
public import Mathlib.Probability.Moments.CovarianceBilin
public import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

@[expose] public section

/-!
# CDIS Probabilités IV: bridge statements

* id 62: Markov's inequality `P(|X| ≥ a) ≤ E(|X|^p) / a^p`. The course states it for `a ∈ ℝ*`,
  which is false for `a < 0` (see `not_markov_of_neg`); the correct hypothesis is `a > 0`.
* id 63: Bienaymé-Chebyshev `P(|X - E X| > a) ≤ Var(X) / a²`. The course does not quantify `a`;
  `not_chebyshev_of_neg` shows it fails for `a < 0`, and `chebyshev_abs_sub` proves it for `a > 0`.
* id 74: strong law of large numbers, almost sure and `L¹` convergence.
* id 79: central limit theorem in the course's normalisation `(S_n - n m) / (σ √n) → N(0,1)`.
* id 90: Lévy's continuity theorem. Part 1 is Mathlib's
  `ProbabilityMeasure.tendsto_iff_tendsto_charFun`; part 2, that a pointwise limit continuous at
  `0` is a characteristic function, is proved here.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal RealInnerProductSpace

namespace CDIS

section Markov

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- CDIS P.IV, id 62 (Markov's inequality), with the corrected hypothesis `0 < a`. -/
theorem markov_abs_pow {X : Ω → ℝ} {p : ℕ} (hp : p ≠ 0) {a : ℝ} (ha : 0 < a)
    (hX : MemLp X p P) :
    P.real {ω | a ≤ |X ω|} ≤ (∫ ω, |X ω| ^ p ∂P) / a ^ p := by
  have hint : Integrable (fun ω ↦ |X ω| ^ p) P := by
    simpa [Real.norm_eq_abs] using hX.integrable_norm_pow hp
  have hset : {ω | a ≤ |X ω|} = {ω | a ^ p ≤ |X ω| ^ p} := by
    ext ω
    exact (pow_le_pow_iff_left₀ ha.le (abs_nonneg _) hp).symm
  have key := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω ↦ by positivity) hint (a ^ p)
  rw [hset, le_div_iff₀ (by positivity), mul_comm]
  exact key

/-- The course's literal statement of id 62 (with `a ∈ ℝ*`) is false: take `p = 1`, `a = -1`,
`X = 0`. The left side is `1` and the right side is `0`. -/
theorem not_markov_of_neg :
    ¬ ∀ (p : ℕ) (a : ℝ) (X : Ω → ℝ), 1 ≤ p → a ≠ 0 → MemLp X p P →
      P.real {ω | a ≤ |X ω|} ≤ (∫ ω, |X ω| ^ p ∂P) / a ^ p := by
  intro h
  have := h 1 (-1) (fun _ ↦ 0) le_rfl (by norm_num) (memLp_const 0)
  norm_num at this

/-- CDIS P.IV, id 63 (Bienaymé-Chebyshev inequality), with the hypothesis `0 < a` that the
course leaves out. -/
theorem chebyshev_abs_sub {X : Ω → ℝ} (hX : MemLp X 2 P) {a : ℝ} (ha : 0 < a) :
    P.real {ω | a < |X ω - ∫ ω', X ω' ∂P|} ≤ Var[X; P] / a ^ 2 := by
  calc P.real {ω | a < |X ω - ∫ ω', X ω' ∂P|}
      ≤ P.real {ω | a ≤ |X ω - ∫ ω', X ω' ∂P|} :=
        measureReal_mono fun _ (hω : a < _) ↦ (le_of_lt hω : a ≤ _)
    _ ≤ Var[X; P] / a ^ 2 := ENNReal.toReal_le_of_le_ofReal
        (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) (meas_ge_le_variance_div_sq hX ha)

/-- CDIS P.IV, id 63: the course states Bienaymé-Chebyshev `P(|X - E X| > a) ≤ Var(X) / a²`
without quantifying `a`; it is false for `a < 0` (take `X = 0`, `a = -1`). -/
theorem not_chebyshev_of_neg :
    ¬ ∀ (a : ℝ) (X : Ω → ℝ), MemLp X 2 P →
      P.real {ω | a < |X ω - ∫ ω', X ω' ∂P|} ≤ Var[X; P] / a ^ 2 := by
  intro h
  have := h (-1) 0 (memLp_const 0)
  norm_num [variance_zero] at this

end Markov

section LLN

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- CDIS P.IV, id 74 (law of large numbers, `L¹` case): for i.i.d. integrable `X n`, the
empirical mean `M_n` converges to `m = E(X₀)` almost surely and in `L¹`. -/
theorem lln_ae_and_L1 {X : ℕ → Ω → ℝ} (hint : Integrable (X 0) P) (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) :
    (∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (∑ i ∈ range n, X i ω) / n) atTop (𝓝 (∫ ω, X 0 ω ∂P))) ∧
      Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ (∑ i ∈ range n, X i ω) / n - ∫ ω, X 0 ω ∂P) 1 P)
        atTop (𝓝 0) := by
  have hpair : Pairwise (Function.onFun (· ⟂ᵢ[P] ·) X) := fun i j hij ↦ hindep.indepFun hij
  refine ⟨strong_law_ae_real X hint hpair hident, ?_⟩
  have := strong_law_Lp le_rfl ENNReal.one_ne_top X (memLp_one_iff_integrable.2 hint) hpair hident
  simpa [smul_eq_mul, inv_mul_eq_div] using this

end LLN

section CLT

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
  {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- CDIS P.IV, id 79 (central limit theorem): for i.i.d. square-integrable `X n` with mean `m`
and variance `σ² > 0`, `(S_n - n m) / (σ √n)` converges in law to `N(0, 1)`. -/
theorem clt_standardized {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P')
    (h2 : MemLp (X 0) 2 P) (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hσ : 0 < Var[X 0; P]) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ (∑ k ∈ range n, X k ω - n * ∫ ω, X 0 ω ∂P) / (√(Var[X 0; P]) * √n))
      atTop Z (fun _ ↦ P) P' := by
  set σ := √(Var[X 0; P]) with hσdef
  have hσ0 : σ ≠ 0 := (Real.sqrt_pos.2 hσ).ne'
  -- `σ Z` has law `N(0, σ²)`, the limit given by Mathlib's central limit theorem.
  have hY : HasLaw (fun ω ↦ σ * Z ω) (gaussianReal 0 (Var[X 0; P]).toNNReal) P' := by
    refine ⟨(measurable_const_mul σ).comp_aemeasurable hZ.aemeasurable, ?_⟩
    rw [show (fun ω ↦ σ * Z ω) = (fun x ↦ σ * x) ∘ Z from rfl,
      ← AEMeasurable.map_map_of_aemeasurable (measurable_const_mul σ).aemeasurable
      hZ.aemeasurable, hZ.map_eq, gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp [hσdef, Real.sq_sqrt hσ.le, hσ.le]
  have h := (tendstoInDistribution_inv_sqrt_mul_sum_sub hY h2 hindep hident).continuous_comp
    (continuous_const_mul σ⁻¹)
  convert h using 2 with n
  · ext ω
    simp only [Function.comp_apply]
    rw [div_eq_mul_inv, mul_inv]
    ring
  · ext ω
    simp [hσ0]

end CLT

section CharFun

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- CDIS P.IV, id 90, part 2 (Lévy's continuity theorem): if the characteristic functions
converge pointwise to a function `φ` continuous at `0`, then `φ` is the characteristic function
of a probability measure `μ₀`, and the sequence converges in law to `μ₀`. -/
theorem exists_tendsto_of_tendsto_charFun {μ : ℕ → ProbabilityMeasure E} {φ : E → ℂ}
    (hφ : ContinuousAt φ 0) (h : ∀ u, Tendsto (fun n ↦ charFun (μ n) u) atTop (𝓝 (φ u))) :
    ∃ μ₀ : ProbabilityMeasure E, charFun (μ₀ : Measure E) = φ ∧ Tendsto μ atTop (𝓝 μ₀) := by
  have h_tight := isTightMeasureSet_of_tendsto_charFun (μ := fun n ↦ (μ n : Measure E)) hφ h
  have h_compact : IsCompact (closure (Set.range μ)) := by
    refine isCompact_closure_of_isTightMeasureSet ?_
    convert h_tight using 1
    ext ν
    simp
  obtain ⟨μ₀, -, ψ, hψ, hlim⟩ := h_compact.tendsto_subseq fun n ↦ subset_closure ⟨n, rfl⟩
  have hφμ₀ : charFun (μ₀ : Measure E) = φ := by
    funext u
    refine tendsto_nhds_unique ?_ ((h u).comp hψ.tendsto_atTop)
    exact ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 hlim u
  refine ⟨μ₀, hφμ₀, ProbabilityMeasure.tendsto_of_tendsto_charFun fun u ↦ ?_⟩
  rw [hφμ₀]
  exact h u

end CharFun

end CDIS
