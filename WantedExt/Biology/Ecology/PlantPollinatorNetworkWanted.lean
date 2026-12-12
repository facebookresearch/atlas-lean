/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.PlantPollinatorNetwork

/-!
# Limits of plant–pollinator networks and concentration of stationary states

Statements about the individual-based model of
`Domains.Biology.Ecology.PlantPollinatorNetwork`:

* `lln_plantPollinator`: for a fixed network, the abundances divided by the carrying capacity `K`
  converge to the solution of the Lotka–Volterra-type system as `K → ∞`;
* `clt_plantPollinator`: the fluctuations of order `√K` converge in distribution to the solution of
  a linear stochastic differential equation;
* `empiricalMeasures_converge`: for many species with random traits and a random network, the
  empirical measures of the solution of the system converge to the solution of the
  integro-differential system, which has densities;
* `stationaryState_atomic`, `no_density_stationaryState`: the stationary states of the
  integro-differential system are not absolutely continuous; for the growth rates of the page they
  are atomic, with at most two plant traits and one pollinator trait.

## Modelling choices

* Convergence in probability. The source states the convergence of the abundances as an almost sure
  one (Proposition 2.1), for the processes built from Poisson point measures on one probability
  space. The statements here are for the law of the jump–hold chain of the jump rates for each `K`
  (`MathlibExt.Probability.LogisticBranching.law`): for every `ε > 0` the probability that the
  rescaled path leaves the `ε`-neighbourhood of the solution on `[0, T]` tends to `0`, the
  coupling-free form of the almost sure statement. The probability is the outer measure of the
  event.
* Deterministic initial data and fixed network. Proposition 2.1 and 2.3 are for a fixed number of
  species; the network and the initial abundances are conditioned on, so that the initial
  abundances divided by `K` converge (as the almost sure hypothesis gives for each outcome) and the
  fluctuations of the initial data converge to a deterministic vector.
* The fluctuations of Proposition 2.3 converge in distribution in the product `D([0, T])^{n+m}` of
  the Skorokhod spaces (`VecSkorokhod`) of the coordinates, which for a continuous limit is the same
  as in the Skorokhod space of the vector processes. The limit is identified by its martingale
  problem (`Network.IsFluctuationSolution`), as for `LogisticTwoTypeWanted`.
* Convergence in law of the empirical measures to a deterministic limit (Proposition 3.2) is
  convergence in probability, uniformly on `[0, T]`, of the integrals against every continuous
  function: the total masses are bounded (assumption (3.3)), on which the weak topology of the
  finite measures on `[0, 1]` is metrized by countably many such integrals.
* The weights `w n i j` are the harvesting coefficients of the links, `0` without a link; the
  product of the independent Bernoulli link indicator and the conditionally independent coefficient
  is again conditionally independent given the traits, with the conditional mean `ϕ c^{n,m}`.
* The positivity hypotheses `k, h ≥ 0` and the rates being nonnegative are those of competition
  and of rates; "increasing" in Proposition 4.5 is read as strictly increasing, which its proof
  uses (for a constant `ψ` stationary states with densities exist).

## References

* S. Billiard, H. Leman, T. Rey and V. C. Tran, *Continuous limits of large plant-pollinator random
  networks and some applications*, MathematicS In Action 14 (2026), 23–54,
  <https://doi.org/10.5802/msia.42>; open copy arXiv:2201.05219v3, whose numbering is used:
  Propositions 2.1, 2.3, 3.2 and 4.5.
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.PlantPollinatorNetworkWanted

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
open MathlibExt.Probability.LogisticBranching (law path)
open Domains.Biology.Ecology.PlantPollinatorNetwork

universe u

variable {n m : ℕ}

/-- **Law of large numbers for a fixed network.** Let the rates be admissible, the weights of the
network nonnegative, and let the numbers of individuals `init K` at time `0` divided by `K`
converge to `x₀`. If `x` is the solution of the Lotka–Volterra-type system from `x₀`, then for every
`T` and `ε > 0` the probability that the abundances divided by `K` of the jump–hold chain with the
jump rates `N.rateMeasure r K` started at `init K` leave the `ε`-neighbourhood of `x` on `[0, T]`
tends to `0` as `K → ∞`. It is the coupling-free form of the almost sure uniform convergence of the
source.

Source: Billiard–Leman–Rey–Tran (2026), Proposition 2.1. -/
theorem_wanted lln_plantPollinator (r : Rates) (hr : r.IsAdmissible) (N : Network n m)
    (hN : N.IsAdmissible) (init : ℕ → State n m) (x₀ : Species n m → ℝ)
    (hinit : ∀ a, Tendsto (fun K : ℕ => (init K a : ℝ) / K) atTop (𝓝 (x₀ a)))
    (x : ℝ → Species n m → ℝ) (hx : N.IsOdeSolution r x₀ x) (T ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun K : ℕ => law (N.rateMeasure r K) (Measure.dirac (init K))
      {ω | ∃ t ∈ Icc 0 T, ∃ a, ε ≤ |(path (N.rateMeasure r K) ω t a : ℝ) / K - x t a|})
      atTop (𝓝 0)

/-- **Central limit theorem for a fixed network.** Let the rates be admissible and of class `C¹`,
the weights nonnegative, `init K` divided by `K` converge to `x₀` and `√K (init K / K - x₀)`
converge to the vector `η₀`. Let `x` be the solution of the system from `x₀`. Then the martingale
problem of the fluctuations (`Network.IsFluctuationSolution`: `dη = D field (x t) η dt` plus
independent Brownian motions with squared coefficients `noise (x t)`) has a solution from `η₀`
(on some probability space and filtration), and for every such solution and every `T > 0` the
paths on `[0, T]` of the fluctuations `√K (S_t / K - x t)` of the jump–hold chain converge in
distribution in the product of the Skorokhod spaces to those of the solution.

Source: Billiard–Leman–Rey–Tran (2026), Proposition 2.3. -/
theorem_wanted clt_plantPollinator (r : Rates) (hr : r.IsAdmissible)
    (hbP : ContDiff ℝ 1 r.bP) (hbA : ContDiff ℝ 1 r.bA) (hdP : ContDiff ℝ 1 r.dP)
    (hdA : ContDiff ℝ 1 r.dA) (N : Network n m) (hN : N.IsAdmissible) (init : ℕ → State n m)
    (x₀ η₀ : Species n m → ℝ)
    (hinit : ∀ a, Tendsto (fun K : ℕ => (init K a : ℝ) / K) atTop (𝓝 (x₀ a)))
    (hfluct : ∀ a, Tendsto (fun K : ℕ => Real.sqrt K * ((init K a : ℝ) / K - x₀ a)) atTop
      (𝓝 (η₀ a)))
    (x : ℝ → Species n m → ℝ) (hx : N.IsOdeSolution r x₀ x) :
    (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 ‹_›)
        (η : ℝ≥0 → Ω → Species n m → ℝ), IsProbabilityMeasure P ∧
        N.IsFluctuationSolution r x η₀ ℱ P η) ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (ℱ : Filtration ℝ≥0 ‹_›) (η : ℝ≥0 → Ω → Species n m → ℝ),
        N.IsFluctuationSolution r x η₀ ℱ P η → ∀ T : ℝ, 0 < T →
          TendstoInDistribution (fun K : ℕ => N.fluctuationPath r x K T) atTop
            (fun ω => restrictVec T η ω)
            (fun K => law (N.rateMeasure r K) (Measure.dirac (init K))) P

/-- **Continuum limit for many species.** Let `x`, `y` be the independent random traits of the plant
and pollinator species, with laws `νP`, `νA` on `[0, 1]`; let the weights `w n i j` of the
random network with `m n` pollinator species satisfy the assumptions of `IsRandomNetwork` with
the link probability `ϕ` and the mean coefficients `c^{n,m}`, which are continuous and such that
`n c^{n,m}` and `m c^{n,m}` converge uniformly on `[0, 1]²` to a Lipschitz function `c`, with
`m n / n → 1`; let the rates be admissible and `k`, `h` nonnegative and Lipschitz on `[0, 1]²`. Let
the initial abundances `P₀ n i`, `A₀ n j` be nonnegative functions of the traits, whose
empirical measures `(1 / n) ∑ᵢ P₀ n i δ_{xᵢ}` and `(1 / m n) ∑ⱼ A₀ n j δ_{yⱼ}` converge weakly
almost surely to `p₀ dx` and `a₀ dx` for continuous bounded nonnegative densities `p₀`, `a₀` on
`[0, 1]`, with total masses bounded by a constant. Then the integro-differential system with the
interaction kernel `ψ = c ϕ` has a unique solution `(P̄, Ā)` in the weak form
(`IsContinuumSolution`), the measures `P̄ t` and `Ā t` have densities with respect to the
Lebesgue measure, and for every family `X n ω` of solutions of the Lotka–Volterra-type systems
of the random networks started at the initial abundances (`Network.IsOdeSolution`), every `T`,
every continuous `f` and every `ε > 0`, the probability that the integral of `f` against the
empirical measure of the plants (resp. the pollinators) at a time in `[0, T]` is at least `ε`
away from `∫ f dP̄ t` (resp. `∫ f dĀ t`) tends to `0`. This is the convergence in law of the
empirical measures in `C([0, T], M_F([0, 1])²)` to the deterministic limit, tested against the
continuous functions.

Source: Billiard–Leman–Rey–Tran (2026), Proposition 3.2 (with Assumptions 1.1, 1.3, 1.5 and 3.1). -/
theorem_wanted empiricalMeasures_converge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (r : Rates) (hr : r.IsAdmissible) (k h : ℝ → ℝ → ℝ) (hkL : IsLipschitzOnSquare k)
    (hhL : IsLipschitzOnSquare h) (hk0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ k u v)
    (hh0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ h u v)
    (x y : ℕ → Ω → ℝ) (νP νA : Measure ℝ) (ϕ : ℝ → ℝ → ℝ) (cnm : ℕ → ℕ → ℝ → ℝ → ℝ) (Kc : ℝ)
    (m : ℕ → ℕ) (w : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin (m n)) ℝ)
    (hnet : IsRandomNetwork μ x y νP νA ϕ cnm Kc m w) (c : ℝ → ℝ → ℝ)
    (hc : IsLipschitzOnSquare c)
    (hcnm : ∀ n, ContinuousOn (Function.uncurry (cnm n (m n))) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hcnm' : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1,
      |(n : ℝ) * cnm n (m n) u v - c u v| ≤ ε ∧ |(m n : ℝ) * cnm n (m n) u v - c u v| ≤ ε)
    (hm : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 1))
    (p₀ a₀ : ℝ → ℝ) (hp₀ : ContinuousOn p₀ (Icc (0 : ℝ) 1)) (ha₀ : ContinuousOn a₀ (Icc (0 : ℝ) 1))
    (hp₀' : ∀ u, 0 ≤ p₀ u) (ha₀' : ∀ u, 0 ≤ a₀ u)
    (hp₀b : ∃ M, ∀ u ∈ Icc (0 : ℝ) 1, p₀ u ≤ M) (ha₀b : ∃ M, ∀ u ∈ Icc (0 : ℝ) 1, a₀ u ≤ M)
    (P₀ : ∀ n : ℕ, Ω → Fin n → ℝ) (A₀ : ∀ n : ℕ, Ω → Fin (m n) → ℝ)
    (hP₀ : ∀ n, Measurable[traitSigma x y n (m n)] (P₀ n))
    (hA₀ : ∀ n, Measurable[traitSigma x y n (m n)] (A₀ n))
    (hP₀nn : ∀ n ω i, 0 ≤ P₀ n ω i) (hA₀nn : ∀ n ω j, 0 ≤ A₀ n ω j)
    (hweak : ∀ᵐ ω ∂μ, ∀ f : ℝ → ℝ, ContinuousOn f (Icc (0 : ℝ) 1) →
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i, P₀ n ω i * f (x i ω)) atTop
        (𝓝 (∫ u in Icc (0 : ℝ) 1, f u * p₀ u)) ∧
      Tendsto (fun n : ℕ => (m n : ℝ)⁻¹ * ∑ j, A₀ n ω j * f (y j ω)) atTop
        (𝓝 (∫ u in Icc (0 : ℝ) 1, f u * a₀ u)))
    (hmass : ∃ C : ℝ, ∀ᵐ ω ∂μ, ∀ n : ℕ,
      (n : ℝ)⁻¹ * ∑ i, P₀ n ω i + (m n : ℝ)⁻¹ * ∑ j, A₀ n ω j < C)
    (X : ∀ n : ℕ, Ω → ℝ → Species n (m n) → ℝ)
    (hX : ∀ᵐ ω ∂μ, ∀ n : ℕ, (randomNetwork x y k h m w n ω).IsOdeSolution r
      (Sum.elim (P₀ n ω) (A₀ n ω)) (X n ω)) :
    (∃! PA : (ℝ≥0 → Measure ℝ) × (ℝ≥0 → Measure ℝ),
        IsContinuumSolution r.gP r.gA k h (fun u v => c u v * ϕ u v) p₀ a₀ PA.1 PA.2) ∧
      ∀ PA : (ℝ≥0 → Measure ℝ) × (ℝ≥0 → Measure ℝ),
        IsContinuumSolution r.gP r.gA k h (fun u v => c u v * ϕ u v) p₀ a₀ PA.1 PA.2 →
        (∀ t, PA.1 t ≪ volume ∧ PA.2 t ≪ volume) ∧
        ∀ (T : ℝ) (f : ℝ → ℝ), Continuous f → ∀ ε : ℝ, 0 < ε →
          Tendsto (fun n : ℕ => μ {ω | ∃ t ∈ Icc 0 T,
            ε ≤ |(n : ℝ)⁻¹ * ∑ i, X n ω t (Sum.inl i) * f (x i ω) -
              ∫ u, f u ∂PA.1 (Real.toNNReal t)|}) atTop (𝓝 0) ∧
          Tendsto (fun n : ℕ => μ {ω | ∃ t ∈ Icc 0 T,
            ε ≤ |(m n : ℝ)⁻¹ * ∑ j, X n ω t (Sum.inr j) * f (y j ω) -
              ∫ u, f u ∂PA.2 (Real.toNNReal t)|}) atTop (𝓝 0)

/-- **The stationary states are atomic.** Let the growth rates have the forms
`gP R = αP R / (βP + γP R) - (dP + δP R)` and `gA R = αA R / (βA + γA R) - dA` for `R ≥ 0` with
all the parameters positive, let the competition kernels be the constants `k ≥ 0` and `h ≥ 0`, and
let `ψ ≥ 0` be continuous and strictly increasing in each variable on `[0, 1]`. Then every
non-null stationary state `(P, A)` of the integro-differential system (`IsStationaryState`) is a
pair of atomic measures `P = p₁ δ_{x₁} + p₂ δ_{x₂}`, `A = a₀ δ_{y₀}` with `p₁, a₀ > 0`, `p₂ ≥ 0` and
`x₁, x₂, y₀ ∈ [0, 1]`, satisfying
`gP (a₀ ψ(x₁, y₀)) = gP (a₀ ψ(x₂, y₀)) = k (p₁ + p₂)` and
`gA (p₁ ψ(x₁, y₀) + p₂ ψ(x₂, y₀)) = h a₀`.

Source: Billiard–Leman–Rey–Tran (2026), Proposition 4.5. -/
theorem_wanted stationaryState_atomic (gP gA : ℝ → ℝ) (αP βP γP dP δP αA βA γA dA : ℝ)
    (hαP : 0 < αP) (hβP : 0 < βP) (hγP : 0 < γP) (hdP : 0 < dP) (hδP : 0 < δP)
    (hαA : 0 < αA) (hβA : 0 < βA) (hγA : 0 < γA) (hdA : 0 < dA)
    (hgP : ∀ R, 0 ≤ R → gP R = αP * R / (βP + γP * R) - (dP + δP * R))
    (hgA : ∀ R, 0 ≤ R → gA R = αA * R / (βA + γA * R) - dA) (k h : ℝ) (hk : 0 ≤ k) (hh : 0 ≤ h)
    (ψ : ℝ → ℝ → ℝ) (hψ0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ ψ u v)
    (hψx : ∀ v ∈ Icc (0 : ℝ) 1, ContinuousOn (fun u => ψ u v) (Icc (0 : ℝ) 1) ∧
      StrictMonoOn (fun u => ψ u v) (Icc (0 : ℝ) 1))
    (hψy : ∀ u ∈ Icc (0 : ℝ) 1, ContinuousOn (fun v => ψ u v) (Icc (0 : ℝ) 1) ∧
      StrictMonoOn (fun v => ψ u v) (Icc (0 : ℝ) 1))
    (P A : Measure ℝ) (hst : IsStationaryState gP gA k h ψ P A) (hnull : P ≠ 0 ∨ A ≠ 0) :
    ∃ a₀ p₁ p₂ x₁ x₂ y₀ : ℝ, 0 < a₀ ∧ 0 < p₁ ∧ 0 ≤ p₂ ∧ x₁ ∈ Icc (0 : ℝ) 1 ∧
      x₂ ∈ Icc (0 : ℝ) 1 ∧ y₀ ∈ Icc (0 : ℝ) 1 ∧
      P = ENNReal.ofReal p₁ • Measure.dirac x₁ + ENNReal.ofReal p₂ • Measure.dirac x₂ ∧
      A = ENNReal.ofReal a₀ • Measure.dirac y₀ ∧
      gP (a₀ * ψ x₁ y₀) = k * (p₁ + p₂) ∧ gP (a₀ * ψ x₂ y₀) = k * (p₁ + p₂) ∧
      gA (p₁ * ψ x₁ y₀ + p₂ * ψ x₂ y₀) = h * a₀

/-- **No stationary state with densities.** Under the hypotheses of `stationaryState_atomic`, the
integro-differential system has no non-null stationary state `(P, A)` with `P` and `A` absolutely
continuous with respect to the Lebesgue measure.

Source: Billiard–Leman–Rey–Tran (2026), Proposition 4.5. -/
theorem_wanted no_density_stationaryState (gP gA : ℝ → ℝ)
    (αP βP γP dP δP αA βA γA dA : ℝ)
    (hαP : 0 < αP) (hβP : 0 < βP) (hγP : 0 < γP) (hdP : 0 < dP) (hδP : 0 < δP)
    (hαA : 0 < αA) (hβA : 0 < βA) (hγA : 0 < γA) (hdA : 0 < dA)
    (hgP : ∀ R, 0 ≤ R → gP R = αP * R / (βP + γP * R) - (dP + δP * R))
    (hgA : ∀ R, 0 ≤ R → gA R = αA * R / (βA + γA * R) - dA) (k h : ℝ) (hk : 0 ≤ k) (hh : 0 ≤ h)
    (ψ : ℝ → ℝ → ℝ) (hψ0 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v ∈ Icc (0 : ℝ) 1, 0 ≤ ψ u v)
    (hψx : ∀ v ∈ Icc (0 : ℝ) 1, ContinuousOn (fun u => ψ u v) (Icc (0 : ℝ) 1) ∧
      StrictMonoOn (fun u => ψ u v) (Icc (0 : ℝ) 1))
    (hψy : ∀ u ∈ Icc (0 : ℝ) 1, ContinuousOn (fun v => ψ u v) (Icc (0 : ℝ) 1) ∧
      StrictMonoOn (fun v => ψ u v) (Icc (0 : ℝ) 1)) :
    ¬ ∃ P A : Measure ℝ, IsStationaryState gP gA k h ψ P A ∧ (P ≠ 0 ∨ A ≠ 0) ∧
      P ≪ volume ∧ A ≪ volume

end WantedExt.Biology.Ecology.PlantPollinatorNetworkWanted
