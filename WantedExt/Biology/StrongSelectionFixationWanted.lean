/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.StructuredSweepFixation
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

/-!
# Fixation times under strong selection in a structured population
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics
open scoped NNReal ENNReal

namespace WantedExt.Biology.StrongSelectionFixationWanted

open Domains.Biology.PopulationGenetics.StructuredSweep

/-- **Fixation time of a strongly beneficial allele across colonies.** For finitely many
colonies, `hm` requires nonnegative off-diagonal backward migration rates, irreducibility,
positive equilibrium weights summing to one, and migration balance. The founder `ι : Fin d`
ensures there is at least one colony. For sufficiently large selection strength `α`, `X α`
is the conditioned Wright–Fisher diffusion with migration coefficient `μ α` and the extremal
entrance law from zero with founder in `ι`, as specified by `IsFounderSolution`.

As `α → ∞`, `(α / log α) T_fix` converges in probability to `2` if `μ ∈ Θ(α)`, and to
`2 + (1 - γ) Δ_ι` if `μ ∈ Θ(α^γ)` with `γ ∈ [0, 1]`. Here `Δ_ι` is `percolationSteps`
on the directed graph of `forwardRate b ρ`, where `a(i,j) = ρ_j b(j,i) / ρ_i`.
If `μ = 1 / log α` eventually, the same scaled fixation time converges in distribution
to `1 + S`, where `S = randomEpidemicTime` driven by independent rate-one exponential
clocks. The epidemic starts with `ι` infected, becomes infectious exactly one time unit
after infection, and infects susceptible `j` at rate `2 ∑ k, ρ k * a(k,j)` over infectious
colonies `k`; `S` is the time when every colony is infectious.

The standard measurability of the fixation time is explicit in `hT`. Almost-sure finite
fixation under conditioning is explicit in `hfix`, so the empty-set convention of the
real-valued `fixationTime` is never used at large `α`. The measures may depend on `α`;
convergence in probability is expressed by vanishing deviation-event probabilities.

Source: Andreas Greven, Peter Pfaffelhuber, Cornelia Pokalyuk and Anton Wakolbinger,
"The fixation time of a strongly beneficial allele in a structured population",
Electronic Journal of Probability 21 (2016), https://doi.org/10.1214/16-EJP3355;
https://doi.org/10.48550/arXiv.1402.1769, Section 2, equations (2.1)–(2.5), Theorem 1,
Definition 2.5 and Theorem 2. -/
theorem_wanted fixationTime_limits {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {d : ℕ} {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
    (hm : IsMigrationModel b ρ) (ι : Fin d) (μ : ℝ → ℝ)
    (hμ : ∀ᶠ α in atTop, 0 < μ α) (P : ℝ → Measure Ω)
    [∀ α, IsProbabilityMeasure (P α)] (ℱ : ℝ → Filtration ℝ≥0 mΩ)
    (X : ℝ → ℝ≥0 → Ω → Fin d → ℝ)
    (hX : ∀ᶠ α in atTop, IsFounderSolution α (μ α) b ρ ι (ℱ α) (P α) (X α))
    (hT : ∀ α, AEMeasurable (fixationTime (X α)) (P α))
    (hfix : ∀ᶠ α in atTop, ∀ᵐ ω ∂P α, ∃ t : ℝ≥0, 0 < t ∧ X α t ω = 1)
    (Q : Measure Ω') [IsProbabilityMeasure Q] (E : Fin d → Ω' → ℝ)
    (hEind : iIndepFun E Q) (hElaw : ∀ j, HasLaw (E j) (expMeasure 1) Q) :
    ((μ =Θ[atTop] fun α => α) → ∀ ε > 0,
      Tendsto (fun α => P α {ω | ε ≤ |α / Real.log α * fixationTime (X α) ω - 2|})
        atTop (𝓝 0)) ∧
    (∀ γ ∈ Set.Icc (0 : ℝ) 1, (μ =Θ[atTop] fun α => α ^ γ) → ∀ ε > 0,
      Tendsto (fun α => P α {ω | ε ≤ |α / Real.log α * fixationTime (X α) ω -
        (2 + (1 - γ) * (percolationSteps (forwardRate b ρ) ι : ℝ))|}) atTop (𝓝 0)) ∧
    ((μ =ᶠ[atTop] fun α => 1 / Real.log α) →
      TendstoInDistribution (fun α ω => α / Real.log α * fixationTime (X α) ω) atTop
        (fun ω => 1 + (randomEpidemicTime (forwardRate b ρ) ρ ι
          (fun j => ENNReal.ofReal (E j ω))).toReal) P Q)

end WantedExt.Biology.StrongSelectionFixationWanted
