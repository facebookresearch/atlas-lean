/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.NestedKingman
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import MathlibExt.Analysis.PDE.CoagulationTransport
public import MathlibExt.Probability.BranchingProcess.FellerDiffusion

/-!
# Coagulation–transport limit of the nested Kingman coalescent

In the nested Kingman coalescent with gene coalescence rate `c > 0`
(`Domains.Biology.PopulationGenetics.Coalescent.NestedKingman`), species merge pairwise at rate
`1`, pooling their gene lineages, and the gene lineages of a species merge pairwise at rate `c`.
Lambert and Schertzer (2020) show that, on the time scale `t / n` and with the numbers of gene
lineages divided by `n`, the empirical distribution of the numbers of gene lineages per species
converges to the solution of the Smoluchowski coagulation–transport equation
(`MathlibExt.Analysis.PDE.CoagulationTransport`) with depletion term `ψ(x) = (c / 2) x²`:

`∂_t d(t, x) = ∂_x (ψ d)(t, x) + (1 / (t + δ)) (d ⋆ d (t, x) - d (t, x))`.

The transport term is the descent from infinity of Kingman's coalescent inside each species,
`ẋ = -(c / 2) x²`, and the coagulation term the merging of species. The theorem below states:

1. (Theorem 5.1) for finite initial populations of order `n`, convergence to the unique weak
   solution with inverse population size `δ = 2 / r`;
2. (Theorems 5.4 and 5.6) for the nested coalescent coming down from infinitely many species,
   convergence to the unique proper solution `μ⁽⁰⁾` of the equation with `δ = 0`, which is
   self-similar, `μ⁽⁰⁾_t = law(Υ / t)`, and the speed of coming down from infinity of the
   number of gene lineages;
3. (Theorem 2.8) the Laplace transform `h(x) = E[e^{-x Υ}]` satisfies `h(x) ≤ e^{-2x / c}` and is
   the unique solution, in the class `𝓔_{A_β}` of Lambert and Schertzer, of
   `A_β h + h² - h = 0`, `h(0) = 1`, `limsup_{x → ∞} h(x) < 1`, where `A_β` is the generator of
   the continuous-state branching process with branching mechanism `(c / 2) u² - u`
   (`MathlibExt.Probability.BranchingProcess.FellerDiffusion`).

Source: A. Lambert and E. Schertzer, "Coagulation-transport equations and the nested
coalescents", Probab. Theory Related Fields 176 (2020), 77–147,
doi:10.1007/s00440-019-00914-4; preprint arXiv:1807.09153, Section 1, Definition 1.6,
Theorems 2.4, 2.7 and 2.8, Definition 5.2, Lemma 5.3 and Theorems 5.1, 5.4 and 5.6.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace WantedExt.Biology.PopulationGenetics.Coalescent.NestedKingmanCoagulationTransportWanted

open MathlibExt.Biology.PopulationGenetics.Coalescent.NestedKingman
open MathlibExt.Analysis.PDE.CoagulationTransport
open MathlibExt.Probability.FellerBranchingDiffusion

/-- **Coagulation–transport limit of the nested Kingman coalescent** (Lambert and Schertzer
2020, Theorems 5.1, 5.4, 5.6, 2.4, 2.7 and 2.8). Let `c > 0` be the rate at which two gene
lineages of the same species merge (species merge pairwise at rate `1`), and
`ψ(x) = (c / 2) x²`. For a state with `s` species carrying `a₁, …, a_s` gene lineages, let
`scaledEmpiricalMeasure n` be the measure `(1 / s) ∑_i δ_{a_i / n}` on `[0, ∞)`
(`NestedKingman.scaledEmpiricalMeasure`), and `levyProkhorovDist` the Lévy–Prokhorov distance,
which metrizes the weak topology.

1. **Finite initial population** (Theorem 5.1, with Theorem 2.4 (i) for the existence and
   uniqueness of the weak solution). For each `n`, run the nested coalescent
   (`NestedKingman.path`) from `s⁽ⁿ⁾_0` species of law `σ n`, carrying independent numbers of
   gene lineages of common law `ξ n`, independent of `s⁽ⁿ⁾_0` and of the driving steps
   (`NestedKingman.lawFrom`, `NestedKingman.iidInitialLaw`): the source's i.i.d. variables
   `X^n_i` are these numbers divided by `n`. Assume that `s⁽ⁿ⁾_0 / n → r ∈ (0, ∞)` in
   `L^{2+ε}` for some `ε > 0`, that `limsup_n E[(X^n_1)²] < ∞`, and that the initial rescaled
   empirical measure converges in law to a probability measure `ν`, in the weak topology of
   finite measures (convergence in probability to the constant `ν`). Then the Smoluchowski
   equation with depletion term `ψ`, inverse population size `δ = 2 / r` and initial condition
   `ν` has a unique weak solution `μ` (`CoagulationTransport.IsWeakSolution`, unique on
   `t ≥ 0`), and `(μ̃⁽ⁿ⁾_t, s⁽ⁿ⁾_{t / n} / n)_{t ≥ 0}`, with
   `μ̃⁽ⁿ⁾_t = scaledEmpiricalMeasure n (state at time t / n)`, converges in law to
   `(μ_t, 2 / (2 / r + t))_{t ≥ 0}` in the Skorokhod space of every `[0, T]`: as the limit is
   deterministic and continuous, this is uniform convergence in probability on `[0, T]` of
   each coordinate, which is what is stated.
2. **Coming down from infinity** (Theorems 5.4 and 5.6, with Theorem 2.7 (i) for the unique
   proper solution, Theorem 2.8 (i) for its self-similarity and Lemma 5.3 for existence). The
   equation with depletion term `ψ` and `δ = 0` has a unique proper solution `μ⁽⁰⁾`
   (`CoagulationTransport.IsProperSolution`, unique on `t > 0`), and there is a probability
   measure `ϒ` on `[0, ∞)`, the law of a random variable `Υ` with `E[Υ] < ∞`, such that
   `μ⁽⁰⁾_t` is the law of `Υ / t` for every `t > 0`. An ∞-population nested Kingman coalescent
   (`NestedKingman.IsInfinitePopulation`: started with infinitely many species, each carrying
   at least one gene lineage) exists, and for every one, `X`, on a probability space `(Ω, P)`:
   the rescaled empirical measures `scaledEmpiricalMeasure n (X (t / n))` converge to `μ⁽⁰⁾_t`
   in the Skorokhod space of every `[τ, T]`, `0 < τ < T`, again stated as uniform convergence
   in probability; and for every `t > 0` the number `ρ_{t / n}` of gene lineages at time `t / n`
   satisfies `ρ_{t / n} / n² → (2 / t) ∫ x μ⁽⁰⁾_t(dx) = 2 E[Υ] / t²` in probability (in law to a
   constant).
3. **Self-similar profile** (Theorem 2.8 (ii), for `ψ(x) = c' x^γ` with `c' = c / 2`, `γ = 2`,
   `β = 1 / (γ - 1) = 1`). Let `h(x) = E[e^{-x Υ}] = ∫ e^{-x y} ϒ(dy)`. Then
   `h(x) ≤ exp (-x (β / c')^β) = exp (-2x / c)`, and `h` is the unique function `f` on
   `[0, ∞)` such that `f(0) = 1`, `limsup_{x → ∞} f(x) < 1` (some `a < 1` bounds `f` near
   `∞`), `f ∈ 𝓔_{A_β}` and `A_β f + f² - f = 0` on `[0, ∞)`. Here `A_β` is the generator of the
   continuous-state branching process with branching mechanism `ψ(u) - β u = (c / 2) u² - u`,
   Feller's branching diffusion with diffusion coefficient `c / 2` and growth rate `1`, and
   `f ∈ 𝓔_{A_β}` (§2.5) means that `f` is continuous with values in `[0, 1]` and that
   `A_β f = g` pointwise (`FellerBranchingDiffusion.HasPointwiseGenerator (c / 2) 1 f g`) for
   some `g` continuous and bounded on `(0, ∞)`.

Conventions. Events about a whole time interval are not assumed measurable: their
probabilities are outer measures. When there is no species, `scaledEmpiricalMeasure` is the zero
measure; this happens with a probability that tends to `0` in part 1 and with probability `0` in
part 2. For `n = 0`, the divisions by `n` read as `0` (and `k / 0 = ∞` in `ℝ≥0∞`); they concern
one index and do not affect the limits.

The representation `Υ = M^{𝐓,(β)}(𝓜^c)` of Theorem 2.8 (i), the mass that the entrance measure
at `0` of the branching particle system along the Yule tree `𝐓` gives to the event `𝓜^c` that
the total mass does not go extinct, is not part of this statement; the law of `Υ` is determined
by part 2, as `μ⁽⁰⁾_1`, and by its Laplace transform `h` in part 3. The species count
`s_{t / n} / n → 2 / t` of Theorem 5.4 is not part of part 2.

Source: A. Lambert and E. Schertzer, "Coagulation-transport equations and the nested
coalescents", Probab. Theory Related Fields 176 (2020), 77–147,
doi:10.1007/s00440-019-00914-4; preprint arXiv:1807.09153, Section 1, Definition 1.6,
Theorems 2.4, 2.7 and 2.8, Definition 5.2, Lemma 5.3 and Theorems 5.1, 5.4 and 5.6. -/
theorem_wanted tendsto_scaledEmpiricalMeasure_coagulationTransport (c : ℝ≥0) (hc : 0 < c) :
    (∀ r : ℝ, 0 < r → ∀ (ν : ProbabilityMeasure ℝ≥0) (σ ξ : ℕ → ProbabilityMeasure ℕ),
      (∃ ε > 0, Tendsto (fun n : ℕ => eLpNorm (fun s : ℕ => (s : ℝ) / n - r)
        (ENNReal.ofReal (2 + ε)) (σ n : Measure ℕ)) atTop (𝓝 0)) →
      limsup (fun n : ℕ => ∫⁻ k, ((k : ℝ≥0∞) / n) ^ 2 ∂(ξ n : Measure ℕ)) atTop < ∞ →
      (∀ ε > 0, Tendsto (fun n : ℕ => iidInitialLaw (σ n) (ξ n)
        {x | ε ≤ levyProkhorovDist (scaledEmpiricalMeasure n x) (ν : Measure ℝ≥0)})
        atTop (𝓝 0)) →
      ∃ μ : ℝ → ProbabilityMeasure ℝ≥0,
        IsWeakSolution (fun x : ℝ => c / 2 * x ^ 2) (2 / r) ν μ ∧
        (∀ μ' : ℝ → ProbabilityMeasure ℝ≥0,
          IsWeakSolution (fun x : ℝ => c / 2 * x ^ 2) (2 / r) ν μ' → EqOn μ' μ (Ici 0)) ∧
        ∀ T ε : ℝ, 0 < ε →
          Tendsto (fun n : ℕ => lawFrom c (iidInitialLaw (σ n) (ξ n))
            {ω | ∃ t ∈ Icc 0 T, ε ≤ levyProkhorovDist
              (scaledEmpiricalMeasure n (path c ω.1 ω.2 (t / n))) (μ t : Measure ℝ≥0)})
            atTop (𝓝 0) ∧
          Tendsto (fun n : ℕ => lawFrom c (iidInitialLaw (σ n) (ξ n))
            {ω | ∃ t ∈ Icc 0 T,
              ε ≤ |((path c ω.1 ω.2 (t / n)).speciesCount : ℝ) / n - 2 / (2 / r + t)|})
            atTop (𝓝 0)) ∧
    ∃ μ₀ : ℝ → ProbabilityMeasure ℝ≥0,
      IsProperSolution (fun x : ℝ => c / 2 * x ^ 2) μ₀ ∧
      (∀ μ' : ℝ → ProbabilityMeasure ℝ≥0,
        IsProperSolution (fun x : ℝ => c / 2 * x ^ 2) μ' → EqOn μ' μ₀ (Ioi 0)) ∧
      ∃ ϒ : ProbabilityMeasure ℝ≥0,
        (∀ t : ℝ, 0 < t →
          (μ₀ t : Measure ℝ≥0) = (ϒ : Measure ℝ≥0).map fun y => y / t.toNNReal) ∧
        Integrable (fun y : ℝ≥0 => (y : ℝ)) (ϒ : Measure ℝ≥0) ∧
        (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : ℝ → Ω → State),
          IsProbabilityMeasure P ∧ IsInfinitePopulation c P X) ∧
        (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (X : ℝ → Ω → State), IsInfinitePopulation c P X →
          (∀ τ T ε : ℝ, 0 < τ → τ < T → 0 < ε →
            Tendsto (fun n : ℕ => P {ω | ∃ t ∈ Icc τ T, ε ≤ levyProkhorovDist
              (scaledEmpiricalMeasure n (X (t / n) ω)) (μ₀ t : Measure ℝ≥0)}) atTop (𝓝 0)) ∧
          ∀ t ε : ℝ, 0 < t → 0 < ε →
            Tendsto (fun n : ℕ => P {ω | ε ≤
              |((X (t / n) ω).geneCount : ℝ) / n ^ 2 -
                2 / t * ∫ y, (y : ℝ) ∂(μ₀ t : Measure ℝ≥0)|}) atTop (𝓝 0)) ∧
        (∀ t : ℝ, 0 < t → 2 / t * ∫ y, (y : ℝ) ∂(μ₀ t : Measure ℝ≥0) =
          2 * (∫ y, (y : ℝ) ∂(ϒ : Measure ℝ≥0)) / t ^ 2) ∧
        (∀ x : ℝ≥0, ∫ y, Real.exp (-((x : ℝ) * y)) ∂(ϒ : Measure ℝ≥0) ≤
          Real.exp (-(2 * (x : ℝ) / c))) ∧
        ∀ f : ℝ≥0 → ℝ,
          (f 0 = 1 ∧ (∃ a < 1, ∀ᶠ x in atTop, f x ≤ a) ∧ Continuous f ∧
            (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
            ∃ g : ℝ≥0 → ℝ, ContinuousOn g (Ioi 0) ∧ (∃ C, ∀ x, 0 < x → |g x| ≤ C) ∧
              HasPointwiseGenerator (c / 2) 1 f g ∧ ∀ x, g x + f x ^ 2 - f x = 0) ↔
          f = fun x : ℝ≥0 => ∫ y, Real.exp (-((x : ℝ) * y)) ∂(ϒ : Measure ℝ≥0)

end WantedExt.Biology.PopulationGenetics.Coalescent.NestedKingmanCoagulationTransportWanted
