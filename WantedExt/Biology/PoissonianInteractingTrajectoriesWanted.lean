/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.InteractingTrajectories.Poisson
public import Domains.Biology.PopulationGenetics.InteractingTrajectories.Slopes
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic

/-!
# Wanted: Poissonian interacting trajectories, and slopes at declared cost `O(kn)`

This module states, without proofs, three results of Friedl, Nemkin and Tóbiás: for Poissonian
interacting trajectories, that the expected number of kinks up to `t` is `O(t)` (Proposition 3.5)
and that the number of kinks per unit time converges almost surely (Corollary 3.7); and that the
slope walk introduced here computes all slope functions at declared cost `O(kn)` for initial slopes
in `{1, …, k}`, for Corollary 3.4. The definitions are in
`Domains.Biology.PopulationGenetics.InteractingTrajectories`.

## References

* K. Friedl, V. Nemkin and A. Tóbiás, *Resident fitness computation in linear time and other
  algorithmic aspects of interacting trajectories*, Random Structures & Algorithms 69 (2026),
  e70087, https://doi.org/10.1002/rsa.70087; numbering of arXiv:2502.11561v4 (the version read).
-/

@[expose] public section

namespace WantedExt.Biology.PoissonianInteractingTrajectoriesWanted

open MeasureTheory ProbabilityTheory Filter Topology
open Domains.Biology.PopulationGenetics.InteractingTrajectories
open scoped NNReal ENNReal

/-- **Expected kinks of Poissonian interacting trajectories grow at most linearly.** Let
$G_0, G_1, \ldots$ be independent exponential random variables of rate $r > 0$, let
$A_0, A_1, \ldots$ be independent random variables with the law $\gamma$, a probability measure on
$\mathbb{R}$ with $\gamma((-\infty, 0]) = 0$, and let $G$ and $A$ be independent. For the system
with the birth times $T_i = G_0 + \cdots + G_{i-1}$ and the initial slopes $A_i$, the number $K_T$
of kinks up to the time $T$ is almost everywhere measurable for every $T$, and there is a constant
$C \ge 0$ such that $\mathbb{E}\, K_T \le C (T + 1)$ for every $T \ge 0$.

Source: Friedl, Nemkin and Tóbiás, Random Structures & Algorithms 69 (2026) e70087,
https://doi.org/10.1002/rsa.70087, Proposition 3.5 and its proof (Section 4.4); numbering of
arXiv:2502.11561v4 (the version read). -/
public theorem_wanted pit_lintegral_kinks_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {r : ℝ≥0} (hr : 0 < r) (γ : Measure ℝ) [IsProbabilityMeasure γ]
    (hγ : γ (Set.Iic 0) = 0) (G A : ℕ → Ω → ℝ) (hG : ∀ i, HasLaw (G i) (expMeasure r) P)
    (hGind : iIndepFun G P) (hA : ∀ i, HasLaw (A i) γ P) (hAind : iIndepFun A P)
    (hGA : IndepFun (fun ω i => G i ω) (fun ω i => A i ω) P) :
    (∀ T : ℝ, AEMeasurable (fun ω => (pitKinks G A T ω : ℝ≥0∞)) P) ∧ ∃ C : ℝ≥0, ∀ T : ℝ, 0 ≤ T →
      ∫⁻ ω, (pitKinks G A T ω : ℝ≥0∞) ∂P ≤ C * (ENNReal.ofReal T + 1)

/-- **Kinks of Poissonian interacting trajectories per unit time.** Let $G_0, G_1, \ldots$ be
independent exponential random variables of rate $r > 0$, let $A_0, A_1, \ldots$ be independent
random variables with the law $\gamma$, a probability measure on $\mathbb{R}$ with
$\gamma((-\infty, 0]) = 0$, and let $G$ and $A$ be independent. For the system with the birth times
$T_i = G_0 + \cdots + G_{i-1}$ and the initial slopes $A_i$, let $K_T$ be the number of kinks up to
the time $T$ and $E_0 = 0, E_1, E_2, \ldots$ the renewal extinction times. Then the renewal cycles,
the pairs $(E_{i+1} - E_i, K_{E_{i+1}} - K_{E_i})$, are independent and identically distributed;
$E_1$ and $K_{E_1}$ are integrable with positive means; and
$K_T / T \to \mathbb{E}\, K_{E_1} / \mathbb{E}\, E_1$ almost surely as $T \to \infty$.

Source's version: Corollary 3.7 states the limit, in $(0, \infty)$ for every $\gamma$. Its proof
states that the kink counts form a renewal reward process with the renewal times $E_i$, with i.i.d.
increments at the $E_i$ that are independent of the $E_i$; here the cycles are stated in the
pairwise form, the pairs of cycle lengths and cycle kink counts being i.i.d.

Source: Friedl, Nemkin and Tóbiás, Random Structures & Algorithms 69 (2026) e70087,
https://doi.org/10.1002/rsa.70087, Corollary 3.7, Equation (11), and the proofs of Proposition 3.5
and Corollary 3.7 (Section 4.4); numbering of arXiv:2502.11561v4 (the version read). -/
public theorem_wanted pit_kinks_div_tendsto {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {r : ℝ≥0} (hr : 0 < r) (γ : Measure ℝ) [IsProbabilityMeasure γ]
    (hγ : γ (Set.Iic 0) = 0) (G A : ℕ → Ω → ℝ) (hG : ∀ i, HasLaw (G i) (expMeasure r) P)
    (hGind : iIndepFun G P) (hA : ∀ i, HasLaw (A i) γ P) (hAind : iIndepFun A P)
    (hGA : IndepFun (fun ω i => G i ω) (fun ω i => A i ω) P) :
    iIndepFun (pitCycle G A) P ∧ (∀ i, IdentDistrib (pitCycle G A i) (pitCycle G A 0) P P) ∧
      Integrable (pitRenewalTime G A 1) P ∧ 0 < ∫ ω, pitRenewalTime G A 1 ω ∂P ∧
      Integrable (fun ω => (pitKinks G A (pitRenewalTime G A 1 ω) ω : ℝ)) P ∧
      0 < ∫ ω, (pitKinks G A (pitRenewalTime G A 1 ω) ω : ℝ) ∂P ∧
      ∀ᵐ ω ∂P, Tendsto (fun T => (pitKinks G A T ω : ℝ) / T) atTop
        (𝓝 ((∫ ω, (pitKinks G A (pitRenewalTime G A 1 ω) ω : ℝ) ∂P) /
          ∫ ω, pitRenewalTime G A 1 ω ∂P))

/-- **Slope functions of interacting trajectories at declared cost at most $C (k + 1)(n + 1)$.**
There is a constant $C$ such that, for every $k$ and every ordered non-degenerate list $\beta$ of
$n$ births whose initial slopes are integers in $\{1, \ldots, k\}$: computing all slope functions
has declared cost at most $C (k + 1)(n + 1)$ under its cost model (one unit per birth, per forward
move and per removed residency of the residency computation, and per pointer move and per visited
residency of the slope walks); and for every $i \le n$ and $s \ge 0$, the slope that the $i$-th
breakpoint list records at $s$ is the right slope $v_i(s)$.

The source does not prove the cost or the correctness of this walk; the algorithm of its Section 5.2
works differently.

Source's version: Corollary 3.4 states that, for any finite, nondegenerate, ordered input of size
$n$ with every initial slope in $\{1, \ldots, k\}$, the slope functions can be computed by a
deterministic algorithm of runtime $O(kn)$.

Source: Friedl, Nemkin and Tóbiás, Random Structures & Algorithms 69 (2026) e70087,
https://doi.org/10.1002/rsa.70087, Corollary 3.4 and its proof (Section 4.3); numbering of
arXiv:2502.11561v4 (the version read). -/
public theorem_wanted allSlopes_time_correct :
    ∃ C : ℕ, ∀ (k : ℕ) (β : List (ℝ × ℝ)), IsOrderedInput β.length (inT β) (inA β) →
      ¬IsDegenerate β.length (inT β) (inA β) →
      (∀ i, 1 ≤ i → i ≤ β.length → ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧ inA β i = m) →
      (allSlopes β).time ≤ C * (k + 1) * (β.length + 1) ∧
        ∀ i ≤ β.length, ∀ s, 0 ≤ s →
          slopeAt ((allSlopes β).ret.getD i []) s = slope β.length (inT β) (inA β) i s

end WantedExt.Biology.PoissonianInteractingTrajectoriesWanted
