/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.Extr
public import MathlibExt.Probability.Statistics.Survival.CoxPartialLikelihood

/-! # Partial likelihood of onset order under a gravity-type invasion hazard

This module proves that the arbitrary positive common baseline cancels from the
gravity-type invasion onset probabilities, from their sum-of-logs partial likelihood,
and from its maximization criterion.

Source: V. Charu, S. Zeger, J. Gog, O. N. Bjørnstad, S. Kissler, L. Simonsen,
B. T. Grenfell and C. Viboud, "Human mobility and the spatial transmission of influenza
in the United States", PLoS Computational Biology 13 (2017), e1005382, Materials and Methods,
"Semi-parametric mechanistic model of the infectious process",
https://doi.org/10.1371/journal.pcbi.1005382.
-/

@[expose] public section

namespace WantedExt.Biology.GravityInvasionWanted

open Finset
open MathlibExt.Probability.Statistics.CoxPartialLikelihood

/-- Population, connectivity and normalization exponents, and external seeding rate. -/
structure Parameters where
  mu : ℝ
  gamma : ℝ
  epsilon : ℝ
  rho : ℝ

/-- Distance weights use the negative connectivity exponent; mobility weights use it directly. -/
def connectivityExponent (distance : Bool) (gamma : ℝ) : ℝ :=
  if distance then -gamma else gamma

/-- The baseline-free invasion weight of candidate $k$ at event $j$: with $N_k$ the population
of $k$, $d_{ik}$ the connection weight from $i$ to $k$ and $e$ the connectivity exponent,
$$w_{jk} = N_k^{\mu}\,\frac{\sum_{i : t_i < t_j} d_{ik}^{e}}
{\left(\sum_{l \ne k} d_{kl}^{e}\right)^{\varepsilon}} + \rho.$$
The numerator uses incoming connections from the locations infected before $t_j$, and the
normalization uses outgoing connections. Outside their usual domains, $x/0 = 0$, $0^0 = 1$,
$0^y = 0$ for $y \ne 0$, and $x^y = |x|^y \cos(\pi y)$ for $x < 0$. The source takes
populations $N_k > 0$ and positive distances or flows $d_{ik}$. -/
noncomputable def invasionWeight {n : ℕ} (t population : Fin n → ℝ)
    (d : Fin n → Fin n → ℝ) (distance : Bool) (θ : Parameters) (j k : Fin n) : ℝ :=
  population k ^ θ.mu *
    (∑ i with t i < t j, d i k ^ connectivityExponent distance θ.gamma) /
      (∑ l with l ≠ k, d k l ^ connectivityExponent distance θ.gamma) ^ θ.epsilon + θ.rho

/-- The intensity of candidate $k$ at event $j$: $\lambda_{jk} = \lambda_0(t_j)\,w_{jk}$, the
baseline $\lambda_0$ at the event time $t_j$ times the invasion weight $w_{jk}$. Every candidate
uses the baseline at $t_j$ and the locations infected before $t_j$, whatever its own onset
time. Charu et al. write this intensity only for city $j$ at its own onset time,
$\lambda(t_j \mid H_{t_j}) = \lambda_0(t_j)\,w_{jj}$ with $\lambda_0$ the baseline hazard, and take
the risk-set terms of $P_j$ at $t_k$ with history $H_{t_k}$; here every candidate is taken at
$t_j$. -/
noncomputable def intensity {n : ℕ} (t population : Fin n → ℝ)
    (d : Fin n → Fin n → ℝ) (distance : Bool) (θ : Parameters)
    (baseline : ℝ → ℝ) (j k : Fin n) : ℝ :=
  baseline (t j) * invasionWeight t population d distance θ j k

/-- The conditional onset probability of candidate $k$ at event $j$:
$$P_{jk} = \frac{\lambda_{jk}}{\sum_{l : t_l \ge t_j} \lambda_{jl}},$$
the intensity of $k$ over the total intensity of the risk set $\{l : t_l \ge t_j\}$, with
$x/0 = 0$. For $k$ in the risk set it is a probability when $\rho \ge 0$, the populations, the
connection weights and the baseline are positive, the normalizations are positive and the
total risk-set intensity is positive. The source prints the denominator as
$\sum_{t_k \ge t_j} \lambda(t_k \mid H_{t_k})$,
with time and history at $t_k$; with that denominator $\lambda_0(t_j)$ cancels only when
$\lambda_0$ is constant, so the source's claim that the baseline need not be estimated fails
for it. Here every risk-set intensity is taken at $t_j$. -/
noncomputable def onsetProbability {n : ℕ} (t population : Fin n → ℝ)
    (d : Fin n → Fin n → ℝ) (distance : Bool) (θ : Parameters)
    (baseline : ℝ → ℝ) (j k : Fin n) : ℝ :=
  intensity t population d distance θ baseline j k /
    ∑ l ∈ riskSet t j, intensity t population d distance θ baseline j l

/-- The partial log-likelihood is the sum of the log probabilities of the observed onsets.
The finite log-likelihood interpretation requires positive observed probabilities. -/
noncomputable def logPartialLikelihood {n : ℕ} (t population : Fin n → ℝ)
    (d : Fin n → Fin n → ℝ) (distance : Bool) (baseline : ℝ → ℝ)
    (θ : Parameters) : ℝ :=
  ∑ j, Real.log (onsetProbability t population d distance θ baseline j j)

/-- The baseline-free log-likelihood
$$\sum_j \log \frac{w_{jj}}{\sum_{k : t_k \ge t_j} w_{jk}},$$
with $w$ the invasion weights, $x/0 = 0$, $\log 0 = 0$ and $\log x = \log |x|$ for
$x < 0$. -/
noncomputable def baselineFreeLogLikelihood {n : ℕ} (t population : Fin n → ℝ)
    (d : Fin n → Fin n → ℝ) (distance : Bool) (θ : Parameters) : ℝ :=
  ∑ j, Real.log (invasionWeight t population d distance θ j j /
    ∑ k ∈ riskSet t j, invasionWeight t population d distance θ j k)

/-- The parameter domain of this formalization: the parameters with $\varepsilon \in [0, 1]$ and
$\rho \ge 0$, every normalization $\left(\sum_{l \ne k} d_{kl}^{e}\right)^{\varepsilon}$
positive, and every observed invasion weight $w_{jj}$ positive. The bounds on $\varepsilon$ and
$\rho$ are this formalization's restriction: the source fits $\mu$, $\gamma$, $\varepsilon$
and $\rho$ by a Nelder–Mead search with no bounds. For positive populations and connection
weights, the positivity conditions exclude undefined divisions and the logarithm of a zero
observed probability. -/
noncomputable def parameterDomain {n : ℕ} (t population : Fin n → ℝ)
    (d : Fin n → Fin n → ℝ) (distance : Bool) : Set Parameters :=
  {θ | θ.epsilon ∈ Set.Icc 0 1 ∧ 0 ≤ θ.rho ∧
    (∀ k, 0 < (∑ l with l ≠ k,
      d k l ^ connectivityExponent distance θ.gamma) ^ θ.epsilon) ∧
    ∀ j, 0 < invasionWeight t population d distance θ j j}

/-- Partial-likelihood estimates are feasible maximizers, when such maximizers exist. -/
noncomputable def IsEstimate {n : ℕ} (t population : Fin n → ℝ)
    (d : Fin n → Fin n → ℝ) (distance : Bool) (baseline : ℝ → ℝ)
    (θ : Parameters) : Prop :=
  θ ∈ parameterDomain t population d distance ∧
    IsMaxOn (logPartialLikelihood t population d distance baseline)
      (parameterDomain t population d distance) θ

/-- Assume distinct onset times, positive populations, positive connection weights $d_{ik}$
for $i \ne k$, a positive baseline, $\varepsilon \in [0, 1]$ and $\rho \ge 0$.
Under the gravity-type invasion hazard, the conditional onset probability is the
candidate's intensity divided by the total intensity of locations still at risk. All
intensities use the event time and the locations infected strictly before that time.
The arbitrary positive common baseline cancels from these probabilities, from their
sum-of-logs partial likelihood, and from its maximization criterion for the four parameters.
For distance connections the exponent is `-gamma`, and positive `gamma` makes the
connection kernel decrease with distance; mobility connections use `gamma`.

Probability normalization is asserted only with positive gravity normalizations and
positive total risk-set hazard. The finite log-likelihood is maximized on `parameterDomain`,
which additionally requires positive probabilities for the observed onsets. These are the
domain conditions needed by the source's divisions and logarithms, not an assumption that
a maximizer exists. In particular, `rho = 0` with an empty initial infected set gives zero
hazard at the first event, so that parameter choice has no finite log-likelihood here.
The displayed real formulas remain totalized outside these domains, including singleton
populations with a zero normalization and zero-hazard events.

Source: V. Charu, S. Zeger, J. Gog, O. N. Bjørnstad, S. Kissler, L. Simonsen,
B. T. Grenfell and C. Viboud, "Human mobility and the spatial transmission of influenza
in the United States", PLoS Computational Biology 13 (2017), e1005382, Materials and Methods,
"Semi-parametric mechanistic model of the infectious process",
https://doi.org/10.1371/journal.pcbi.1005382. -/
public theorem partialLikelihood_baseline_free
    (n : ℕ) (t population : Fin n → ℝ) (d : Fin n → Fin n → ℝ)
    (distance : Bool) (θ : Parameters) (baseline : ℝ → ℝ)
    (ht : Function.Injective t) (hpopulation : ∀ k, 0 < population k)
    (hd : ∀ i k, i ≠ k → 0 < d i k)
    (hbaseline : ∀ s, 0 < baseline s)
    (hepsilon : θ.epsilon ∈ Set.Icc 0 1) (hrho : 0 ≤ θ.rho) :
    (∀ j k : Fin n, k ∈ riskSet t j →
      onsetProbability t population d distance θ baseline j k =
        invasionWeight t population d distance θ j k /
          ∑ l ∈ riskSet t j, invasionWeight t population d distance θ j l) ∧
    (∀ j : Fin n,
      (∀ k, 0 < (∑ l with l ≠ k,
        d k l ^ connectivityExponent distance θ.gamma) ^ θ.epsilon) →
      0 < (∑ k ∈ riskSet t j, intensity t population d distance θ baseline j k) →
      (∀ k ∈ riskSet t j,
        onsetProbability t population d distance θ baseline j k ∈ Set.Icc 0 1) ∧
      (∑ k ∈ riskSet t j, onsetProbability t population d distance θ baseline j k) = 1) ∧
    logPartialLikelihood t population d distance baseline θ =
      baselineFreeLogLikelihood t population d distance θ ∧
    (∀ estimate : Parameters,
      IsEstimate t population d distance baseline estimate ↔
        estimate ∈ parameterDomain t population d distance ∧
          IsMaxOn (baselineFreeLogLikelihood t population d distance)
            (parameterDomain t population d distance) estimate) ∧
    connectivityExponent false θ.gamma = θ.gamma ∧
    connectivityExponent true θ.gamma = -θ.gamma ∧
    (0 < θ.gamma →
      AntitoneOn (fun x : ℝ => x ^ connectivityExponent true θ.gamma) (Set.Ioi 0)) := by
  have _ht' := ht
  have _hepsilon' := hepsilon
  have hcancel : ∀ (θ' : Parameters) (j k : Fin n), k ∈ riskSet t j →
      onsetProbability t population d distance θ' baseline j k =
        invasionWeight t population d distance θ' j k /
          ∑ l ∈ riskSet t j, invasionWeight t population d distance θ' j l := by
    intro θ' j k _
    have hb_ne : baseline (t j) ≠ 0 := ne_of_gt (hbaseline (t j))
    have hsum : (∑ l ∈ riskSet t j, intensity t population d distance θ' baseline j l) =
        baseline (t j) * ∑ l ∈ riskSet t j, invasionWeight t population d distance θ' j l := by
      simp only [intensity, Finset.mul_sum]
    unfold onsetProbability
    rw [hsum]
    unfold intensity
    exact mul_div_mul_left _ _ hb_ne
  refine ⟨hcancel θ, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro j hnorm hpos
    have hw_nonneg : ∀ k ∈ riskSet t j,
        0 ≤ invasionWeight t population d distance θ j k := by
      intro k hk
      have hmem : t j ≤ t k := by
        simpa [riskSet] using hk
      have hpop : 0 < population k ^ θ.mu :=
        Real.rpow_pos_of_pos (hpopulation k) _
      have hnum : 0 ≤ ∑ i with t i < t j, d i k ^ connectivityExponent distance θ.gamma := by
        apply Finset.sum_nonneg
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        have hik : i ≠ k := by
          intro h
          subst h
          have : t i < t i := lt_of_lt_of_le hi hmem
          exact lt_irrefl _ this
        exact le_of_lt (Real.rpow_pos_of_pos (hd i k hik) _)
      have hden : 0 < (∑ l with l ≠ k,
          d k l ^ connectivityExponent distance θ.gamma) ^ θ.epsilon := hnorm k
      have hfrac : 0 ≤ population k ^ θ.mu *
          (∑ i with t i < t j, d i k ^ connectivityExponent distance θ.gamma) /
            (∑ l with l ≠ k, d k l ^ connectivityExponent distance θ.gamma) ^ θ.epsilon :=
        div_nonneg (mul_nonneg (le_of_lt hpop) hnum) (le_of_lt hden)
      unfold invasionWeight
      exact add_nonneg hfrac hrho
    have hint_nonneg : ∀ k ∈ riskSet t j,
        0 ≤ intensity t population d distance θ baseline j k := by
      intro k hk
      unfold intensity
      exact mul_nonneg (le_of_lt (hbaseline (t j))) (hw_nonneg k hk)
    have hmem : ∀ k ∈ riskSet t j,
        onsetProbability t population d distance θ baseline j k ∈ Set.Icc 0 1 := by
      intro k hk
      have hle : intensity t population d distance θ baseline j k ≤
          ∑ l ∈ riskSet t j, intensity t population d distance θ baseline j l :=
        Finset.single_le_sum hint_nonneg hk
      unfold onsetProbability
      constructor
      · exact div_nonneg (hint_nonneg k hk) (le_of_lt hpos)
      · exact (div_le_one hpos).mpr hle
    have hsum_one : (∑ k ∈ riskSet t j,
        onsetProbability t population d distance θ baseline j k) = 1 := by
      have h : (∑ k ∈ riskSet t j,
          onsetProbability t population d distance θ baseline j k) =
          (∑ k ∈ riskSet t j, intensity t population d distance θ baseline j k) /
            (∑ l ∈ riskSet t j, intensity t population d distance θ baseline j l) := by
        simp only [onsetProbability, Finset.sum_div]
      rw [h]
      exact div_self (ne_of_gt hpos)
    exact ⟨hmem, hsum_one⟩
  · unfold logPartialLikelihood baselineFreeLogLikelihood
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    exact hcancel θ j j (mem_riskSet t j)
  · have hfun : logPartialLikelihood t population d distance baseline =
        baselineFreeLogLikelihood t population d distance := by
      funext θ'
      unfold logPartialLikelihood baselineFreeLogLikelihood
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      exact hcancel θ' j j (mem_riskSet t j)
    intro estimate
    unfold IsEstimate
    rw [hfun]
  · intro hγ
    have hr : connectivityExponent true θ.gamma ≤ 0 := by
      unfold connectivityExponent
      simp only [ite_true]
      exact neg_nonpos.mpr (le_of_lt hγ)
    exact Real.antitoneOn_rpow_Ioi_of_exponent_nonpos hr

end WantedExt.Biology.GravityInvasionWanted
