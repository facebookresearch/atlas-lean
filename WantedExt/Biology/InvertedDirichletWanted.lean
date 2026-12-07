/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Haldane
public import Domains.Biology.PopulationGenetics.Ewens
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace WantedExt.Biology.InvertedDirichletWanted

open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators ENNReal Topology

/-- The number of lineages at locus `i` after `n` events, starting with no immortal lineages:
the number of the first `n` events of the sequence `a` that fall at locus `i`. -/
def lineageCount {L : ℕ} (a : ℕ → Fin (L + 1)) (n : ℕ) (i : Fin (L + 1)) : ℕ :=
  ((Finset.range n).filter fun m => a m = i).card

/-- The probability that, in state `k` (lineage counts per locus), the next event falls at
locus `i`: `(kᵢ s + Θᵢ s) / ∑ⱼ (kⱼ s + Θⱼ s)`, from splitting rate `s` and immigration
rates `Θᵢ s`. These are the rates of the Yule establishment approximation. -/
noncomputable def eventProb {L : ℕ} (Θ : Fin (L + 1) → ℝ) (s : ℝ)
    (k : Fin (L + 1) → ℕ) (i : Fin (L + 1)) : ℝ :=
  ((k i : ℝ) * s + Θ i * s) / ∑ j, ((k j : ℝ) * s + Θ j * s)

/-- `A` is the Yule event chain from the empty state: `A ω n` is the locus receiving the
`n`-th new lineage, `A` is measurable, and for every `n` and loci `a 0, …, a (n - 1)` the
probability that the first `n` events fall at those loci is
`∏_{m < n} eventProb Θ s (lineageCount a m) (a m)`. These cylinder probabilities specify the
process independently of its proposed limiting law. -/
def IsYuleEventProcess {L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Θ : Fin (L + 1) → ℝ) (s : ℝ) (P : Measure Ω)
    (A : Ω → ℕ → Fin (L + 1)) : Prop :=
  Measurable A ∧ ∀ (n : ℕ) (a : ℕ → Fin (L + 1)),
    P {ω | ∀ m < n, A ω m = a m} =
      ∏ m ∈ Finset.range n, ENNReal.ofReal (eventProb Θ s (lineageCount a m) (a m))

/-- The joint vector of ratios to locus `0` (locus 1 in the source).
Division is totalized at zero; the limit statement asserts reference-count divergence. -/
noncomputable def lineageRatios {L : ℕ} (a : ℕ → Fin (L + 1)) (n : ℕ) : Fin L → ℝ :=
  fun i => (lineageCount a n i.succ : ℝ) / (lineageCount a n 0 : ℝ)

/-- First event index at which the reference count reaches `m`.
The infimum returns zero if this count is never reached. -/
noncomputable def referenceHit {L : ℕ} (a : ℕ → Fin (L + 1)) (m : ℕ) : ℕ :=
  sInf {n : ℕ | m ≤ lineageCount a n 0}

/-- The joint law of the ratios `G (i + 1) / G 0`, `i < L`, where `G 0, …, G L` are independent
gamma variables with shapes `Θ 0, …, Θ L` and common rate 1. -/
noncomputable def gammaRatioMeasure {L : ℕ} (Θ : Fin (L + 1) → ℝ) :
    Measure (Fin L → ℝ) :=
  Measure.map (fun g : Fin (L + 1) → ℝ => fun i : Fin L => g i.succ / g 0)
    (Measure.pi fun i => gammaMeasure (Θ i) 1)

/-- The inverted Dirichlet density with parameters `Θ 0, …, Θ L`: on the positive orthant,
`x ↦ (1 / B(Θ)) ∏ᵢ xᵢ ^ (Θ (i + 1) - 1) · (1 + ∑ᵢ xᵢ) ^ (-∑ᵢ Θᵢ)`, where
`B(Θ) = (∏ᵢ Γ(Θᵢ)) / Γ(∑ᵢ Θᵢ)`, and zero outside it. -/
noncomputable def invertedDirichletDensity {L : ℕ} (Θ : Fin (L + 1) → ℝ)
    (x : Fin L → ℝ) : ℝ≥0∞ :=
  if ∀ i, 0 < x i then
    ENNReal.ofReal (Real.Gamma (∑ i, Θ i) / (∏ i, Real.Gamma (Θ i)) *
      (∏ i, (x i) ^ (Θ i.succ - 1)) *
      (1 + ∑ i, x i) ^ (-(∑ i, Θ i)))
  else 0

/-- **Inverted Dirichlet limit of lineage-count ratios in the Yule establishment approximation, and its preservation in the deterministic phase.**
For finitely many loci with positive mutation parameters `Θ i = 2 * Nₑ * μ i`,
the Yule establishment approximation, initialized with no immortal lineages,
has joint ratio limit given by independent gamma ratios and the displayed
inverted Dirichlet density. The reference count tends to infinity almost surely;
convergence holds both by event number and at its successive reference-count
hitting times. The event chain and limit law are independent of positive selection
strength. This is an unbounded approximation, not a limit of counts in a fixed
finite population.

The biological interpretation is a panmictic haploid population with forward
mutation only, complete redundancy of derived alleles and fitness `s_b * Z`.
Haldane's small-selection approximation is formalized by
`MathlibExt.Biology.PopulationGenetics.Haldane.tendsto_survivalProb_div`;
`MathlibExt.Biology.PopulationGenetics.Ewens.hoppeLaw` supplies the related
partition-valued urn background. Neither is assumed to provide a finite-colour
Dirichlet limit or an exact finite-selection establishment probability.

During the deterministic phase, the linkage-equilibrium ODE preserves the ratios
and their law on any closed observation interval where the reference frequency
is nonzero. The conclusion is conditional on this ODE, without an assertion
about arbitrary linkage.

Source: I. Höllinger, P. S. Pennings and J. Hermisson, "Polygenic adaptation:
From sweeps to subtle frequency shifts", PLoS Genetics 15 (2019), e1008035,
Methods, Equations (1), (3)–(7), https://doi.org/10.1371/journal.pgen.1008035. -/
public theorem_wanted invertedDirichlet_limit_and_preservation
    {Ω : Type*} [MeasurableSpace Ω] (L : ℕ) (Nₑ : ℝ) (μ : Fin (L + 1) → ℝ)
    (hNₑ : 0 < Nₑ) (hμ : ∀ i, 0 < μ i) (s_b : ℝ) (hs_b : 0 < s_b)
    (P : Measure Ω) [IsProbabilityMeasure P] (A : Ω → ℕ → Fin (L + 1))
    (hurn : IsYuleEventProcess (fun i => 2 * Nₑ * μ i) s_b P A) :
    let Θ : Fin (L + 1) → ℝ := fun i => 2 * Nₑ * μ i
    (∀ (k : Fin (L + 1) → ℕ) (i : Fin (L + 1)),
      eventProb Θ s_b k i = ((k i : ℝ) + Θ i) / ∑ j, ((k j : ℝ) + Θ j)) ∧
    (∀ s : ℝ, 0 < s → IsYuleEventProcess Θ s P A) ∧
    IsProbabilityMeasure (gammaRatioMeasure Θ) ∧
    gammaRatioMeasure Θ = volume.withDensity (invertedDirichletDensity Θ) ∧
    ∃ R : Ω → Fin L → ℝ, Measurable R ∧ HasLaw R (gammaRatioMeasure Θ) P ∧
      (∀ᵐ ω ∂P,
        (∀ i, 0 < R ω i) ∧
        Tendsto (fun n => lineageCount (A ω) n 0) atTop atTop ∧
        (∀ m, lineageCount (A ω) (referenceHit (A ω) m) 0 = m) ∧
        Tendsto (lineageRatios (A ω)) atTop (𝓝 (R ω))) ∧
      TendstoInDistribution (fun n ω => lineageRatios (A ω) n) atTop R (fun _ => P) P ∧
      TendstoInDistribution (fun m ω => lineageRatios (A ω) (referenceHit (A ω) m))
        atTop R (fun _ => P) P ∧
      (∀ (a b : ℝ), a ≤ b →
        ∀ (p : ℝ → Ω → Fin (L + 1) → ℝ) (Zbar : ℝ → Ω → ℝ),
        (∀ t ∈ Icc a b, Measurable (p t)) →
        (∀ᵐ ω ∂P,
          (∀ i : Fin L, p a ω i.succ / p a ω 0 = R ω i) ∧
          ∀ t ∈ Icc a b, p t ω 0 ≠ 0 ∧
            ∀ i, HasDerivAt (fun u => p u ω i)
              (s_b * p t ω i * (1 - Zbar t ω)) t) →
        (∀ᵐ ω ∂P, ∀ t ∈ Icc a b, ∀ i : Fin L,
          HasDerivAt (fun u => p u ω i.succ / p u ω 0) 0 t ∧
            p t ω i.succ / p t ω 0 = R ω i) ∧
        (∀ t ∈ Icc a b,
          HasLaw (fun ω => fun i : Fin L => p t ω i.succ / p t ω 0)
            (gammaRatioMeasure Θ) P))

end WantedExt.Biology.InvertedDirichletWanted
