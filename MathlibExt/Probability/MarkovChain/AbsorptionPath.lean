/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.FiniteMarkovChain
public import MathlibExt.Probability.MarkovChain.AbsorptionTimes
public import Mathlib.LinearAlgebra.Matrix.Stochastic
import MathlibExt.Probability.MarkovChain.AbsorptionProbability

/-!
# Absorption of a finite Markov chain along its paths

Let `P` be a stochastic matrix on the states `{0, …, M}` (`StochasticMatrix M`) and let `X` be a
Markov chain with transition matrix `P` (`IsFiniteMarkovChain X P ℱ μ`) that starts at a state `i`
almost surely.

* `IsFiniteMarkovChain.measureReal_eq_matPow`: the law of `X t` is row `i` of the `t`-th power of
  `P`: `P(X t = j) = P^t(i, j)`.
* `IsFiniteMarkovChain.ae_stay_of_prob_eq_one`: a chain at an absorbing state `a`, one with
  `P(a, a) = 1`, is there at the next step almost surely.
* `IsFiniteMarkovChain.measureReal_exists_eq_absorptionProb`: the probability that the chain ever
  visits an absorbing state `a` is the limit `StochasticMatrix.absorptionProb P i a` of
  `P^t(i, a)` as `t → ∞`.

Supporting results on the matrix: `StochasticMatrix.toMatrix_mem_rowStochastic` (the underlying
matrix is row-stochastic, the hypothesis of the results of
`MathlibExt.Probability.MarkovChain.AbsorptionProbability`) and
`StochasticMatrix.tendsto_matPow_absorptionProb` (`P^t(i, a)` converges for an absorbing `a`).

## Implementation notes

The law of `X t` follows by induction on `t` from the one-step law
`IsFiniteMarkovChain.map_succ_eq_bind`. At an absorbing state the Markov property gives
`P(X t = a, X (t + 1) ≠ a) = 0`, so the events `{X t = a}` increase up to null sets, and the
probability of their union is the limit of their probabilities, `P^t(i, a)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset

namespace StochasticMatrix

variable {M : ℕ}

/-- **The matrix of a stochastic matrix is row-stochastic.** For a stochastic matrix $P$ on the
states $\{0, \dots, M\}$, the underlying matrix `P.toMatrix` has nonnegative entries and rows
summing to $1$: `P.toMatrix ∈ Matrix.rowStochastic ℝ (Fin (M + 1))`.

Source: derived here, from the fields `StochasticMatrix.nonneg` and `StochasticMatrix.row_sum`. -/
theorem toMatrix_mem_rowStochastic (P : StochasticMatrix M) :
    P.toMatrix ∈ Matrix.rowStochastic ℝ (Fin (M + 1)) :=
  Matrix.mem_rowStochastic_iff_sum.2 ⟨P.nonneg, P.row_sum⟩

/-- **Convergence to the absorption probability.** For a stochastic matrix $P$ on the states
$\{0, \dots, M\}$, an absorbing state $a$ ($P(a, a) = 1$) and a state $i$, the $t$-step
transition probability $P^t(i, a)$ converges, as $t \to \infty$, to `absorptionProb P i a`.

Source: derived here, from `Matrix.tendsto_pow_apply_of_absorbing` and `matPow_eq_pow`. -/
theorem tendsto_matPow_absorptionProb (P : StochasticMatrix M) {a : Fin (M + 1)}
    (ha : P.prob a a = 1) (i : Fin (M + 1)) :
    Tendsto (fun t => P.matPow t i a) atTop (𝓝 (P.absorptionProb i a)) := by
  have h := Matrix.tendsto_pow_apply_of_absorbing P.toMatrix_mem_rowStochastic (z := a) ha i
  simp_rw [← P.matPow_eq_pow] at h
  exact h

end StochasticMatrix

namespace MathlibExt.Probability.FiniteMarkovChain

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {M : ℕ}
  {P : StochasticMatrix M} {X : ℕ → Ω → Fin (M + 1)} {ℱ : Filtration ℕ m}

-- The law of `X t`, as a measure on the states, puts mass `P^t(i, j)` on `j`.
private theorem IsFiniteMarkovChain.map_singleton_eq_matPow (hX : IsFiniteMarkovChain X P ℱ μ)
    {i : Fin (M + 1)} (h0 : ∀ᵐ ω ∂μ, X 0 ω = i) (t : ℕ) (j : Fin (M + 1)) :
    μ.map (X t) {j} = ENNReal.ofReal (P.matPow t i j) := by
  have hmeas : ∀ n, Measurable (X n) := fun n => (hX.adapted n).mono (ℱ.le n) le_rfl
  induction t generalizing j with
  | zero =>
    rw [Measure.map_apply (hmeas 0) (measurableSet_singleton j)]
    by_cases hij : i = j
    · subst hij
      simp only [StochasticMatrix.matPow, ite_true, ENNReal.ofReal_one]
      rw [← prob_compl_eq_zero_iff (hmeas 0 (measurableSet_singleton _))]
      exact ae_iff.1 h0
    · simp only [StochasticMatrix.matPow, hij, ite_false, ENNReal.ofReal_zero]
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 h0)
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
      simp only [Set.mem_ofPred_eq, hω]
      exact Ne.symm hij
  | succ t ih =>
    rw [hX.map_succ_eq_bind t, Measure.bind_apply (measurableSet_singleton j)
      (finiteChainKernel P).measurable.aemeasurable, lintegral_fintype]
    have hk : ∀ k, finiteChainKernel P k {j} = ENNReal.ofReal (P.prob k j) := fun k => by
      have h := finiteChainKernel_apply P k {j}
      rwa [Finset.coe_singleton, Finset.sum_singleton] at h
    simp_rw [hk, ih, ← ENNReal.ofReal_mul (P.nonneg _ _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (P.nonneg _ _)
      (StochasticMatrix.matPow_nonneg P _ _ _)), StochasticMatrix.matPow_add]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by rw [StochasticMatrix.matPow_one, mul_comm]

/-- **Law of a finite Markov chain at a fixed time.** Let $\mu$ be a probability measure and let
$X$ be a Markov chain under $\mu$ with transition matrix $P$ on the states $\{0, \dots, M\}$
(`IsFiniteMarkovChain X P ℱ μ`) that starts at the state $i$ almost surely. Then for every time
$t$ and state $j$, $\mu(X_t = j) = P^t(i, j)$, the entry of the $t$-th power of $P$
(`StochasticMatrix.matPow`).

Source: derived here, by induction on $t$ from the one-step law
`IsFiniteMarkovChain.map_succ_eq_bind`. -/
theorem IsFiniteMarkovChain.measureReal_eq_matPow (hX : IsFiniteMarkovChain X P ℱ μ)
    {i : Fin (M + 1)} (h0 : ∀ᵐ ω ∂μ, X 0 ω = i) (t : ℕ) (j : Fin (M + 1)) :
    μ.real {ω | X t ω = j} = P.matPow t i j := by
  have hmeas : Measurable (X t) := (hX.adapted t).mono (ℱ.le t) le_rfl
  rw [measureReal_def, show {ω | X t ω = j} = X t ⁻¹' {j} from rfl,
    ← Measure.map_apply hmeas (measurableSet_singleton j), hX.map_singleton_eq_matPow h0,
    ENNReal.toReal_ofReal (StochasticMatrix.matPow_nonneg P _ _ _)]

/-- **A finite Markov chain stays at an absorbing state.** Let $\mu$ be a probability measure, let
$X$ be a Markov chain under $\mu$ with transition matrix $P$ on the states $\{0, \dots, M\}$
(`IsFiniteMarkovChain X P ℱ μ`) and let $a$ be an absorbing state, $P(a, a) = 1$. Then for every
time $t$, almost surely, $X_t = a$ implies $X_{t+1} = a$.

Source: derived here, from the Markov property `IsFiniteMarkovChain.markov_prop` integrated over
the event $\{X_t = a\}$. -/
theorem IsFiniteMarkovChain.ae_stay_of_prob_eq_one (hX : IsFiniteMarkovChain X P ℱ μ)
    {a : Fin (M + 1)} (ha : P.prob a a = 1) (t : ℕ) :
    ∀ᵐ ω ∂μ, X t ω = a → X (t + 1) ω = a := by
  have hmeas : ∀ n, Measurable (X n) := fun n => (hX.adapted n).mono (ℱ.le n) le_rfl
  set A := {ω | X t ω = a}
  set B := {ω | X (t + 1) ω = a}
  have hA : MeasurableSet[ℱ t] A := hX.adapted t (measurableSet_singleton _)
  have hA' : MeasurableSet A := ℱ.le t _ hA
  have hB : MeasurableSet B := hmeas (t + 1) (measurableSet_singleton _)
  have hf : (fun ω => if X (t + 1) ω = a then (1 : ℝ) else 0) = B.indicator 1 := by
    funext ω; by_cases h : X (t + 1) ω = a <;> simp [B, h]
  have hint : Integrable (B.indicator (1 : Ω → ℝ)) μ := (integrable_const 1).indicator hB
  have h1 := setIntegral_condExp (ℱ.le t) hint hA
  rw [← hf] at h1
  rw [setIntegral_congr_ae hA' ((hX.markov_prop t a).mono fun ω h _ => h)] at h1
  rw [setIntegral_congr_fun hA' (fun ω (hω : X t ω = a) => by
    rw [hω, ha])] at h1
  rw [hf, integral_indicator_one hB] at h1
  rw [integral_const, smul_eq_mul, mul_one, measureReal_restrict_apply_univ,
    measureReal_restrict_apply hB, Set.inter_comm] at h1
  have h2 := measureReal_inter_add_sdiff (μ := μ) (s := A) hB
  have h3 : μ.real (A \ B) = 0 := by linarith
  rw [ae_iff]
  refine (measureReal_eq_zero_iff (by finiteness)).1 ?_
  convert h3 using 2
  ext ω
  simp [A, B]

/-- **Absorption probability of a finite Markov chain along its paths.** Let $\mu$ be a probability
measure and let $X$ be a Markov chain under $\mu$ with transition matrix $P$ on the states
$\{0, \dots, M\}$ (`IsFiniteMarkovChain X P ℱ μ`) that starts at the state $i$ almost surely, and
let $a$ be an absorbing state, $P(a, a) = 1$. Then the probability that the chain ever visits $a$
is the absorption probability `StochasticMatrix.absorptionProb P i a`, the limit of $P^t(i, a)$
as $t \to \infty$:

$$\mu(\exists t,\ X_t = a) = \lim_{t \to \infty} P^t(i, a).$$

Source: derived here: the events $\{X_t = a\}$ increase up to null sets
(`IsFiniteMarkovChain.ae_stay_of_prob_eq_one`), so the probability of their union is the limit
of their probabilities $P^t(i, a)$ (`IsFiniteMarkovChain.measureReal_eq_matPow`), which converges
by `StochasticMatrix.tendsto_matPow_absorptionProb`. -/
theorem IsFiniteMarkovChain.measureReal_exists_eq_absorptionProb
    (hX : IsFiniteMarkovChain X P ℱ μ) {i : Fin (M + 1)} (h0 : ∀ᵐ ω ∂μ, X 0 ω = i)
    {a : Fin (M + 1)} (ha : P.prob a a = 1) :
    μ.real {ω | ∃ t, X t ω = a} = P.absorptionProb i a := by
  set E : ℕ → Set Ω := fun t => {ω | X t ω = a}
  have hstay : ∀ᵐ ω ∂μ, ∀ t, X t ω = a → X (t + 1) ω = a :=
    ae_all_iff.2 (hX.ae_stay_of_prob_eq_one ha)
  have hF : ∀ t, Set.accumulate E t =ᵐ[μ] E t := fun t => by
    filter_upwards [hstay] with ω h
    refine ⟨fun hω => ?_, fun hω => Set.mem_accumulate.2 ⟨t, le_rfl, hω⟩⟩
    obtain ⟨s, hst, hs⟩ := Set.mem_accumulate.1 hω
    induction t, hst using Nat.le_induction with
    | base => exact hs
    | succ t _ ih => exact h t (ih (Set.mem_accumulate.2 ⟨s, by omega, hs⟩))
  have hlim := tendsto_measure_iUnion_atTop (μ := μ) (Set.monotone_accumulate (s := E))
  rw [Set.iUnion_accumulate] at hlim
  have hlim' : Tendsto (fun t => μ.real (E t)) atTop (𝓝 (μ.real (⋃ t, E t))) := by
    have := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp hlim
    refine this.congr fun t => ?_
    simp only [Function.comp_apply, measureReal_def, measure_congr (hF t)]
  have hset : {ω | ∃ t, X t ω = a} = ⋃ t, E t := by
    ext ω; simp [E]
  rw [hset]
  refine tendsto_nhds_unique hlim' ?_
  simp_rw [E, hX.measureReal_eq_matPow h0]
  exact P.tendsto_matPow_absorptionProb ha i

end MathlibExt.Probability.FiniteMarkovChain
