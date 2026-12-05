/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.SingularStrategyClassificationBranchingPoint
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace WantedExt.Biology.CompetitionInducedDormancyBranchingWanted

open MeasureTheory ProbabilityTheory Filter Topology
open WantedExt.Biology.Ecology.SingularStrategyClassificationWanted
open scoped NNReal ENNReal

/-- Lists of traits carry the measurable structure of their length and coordinate vector. -/
local instance : MeasurableSpace (List ℝ) :=
  MeasurableSpace.comap (fun s : List ℝ => (⟨s.length, s.get⟩ : Σ n : ℕ, Fin n → ℝ))
    inferInstance

/-- Gaussian birth rate with width `b`; natural mortality is zero. -/
noncomputable def birth (b x : ℝ) : ℝ := Real.exp (-x ^ 2 / (2 * b ^ 2))

/-- Gaussian competition kernel with width `a`. -/
noncomputable def competition (a x y : ℝ) : ℝ :=
  Real.exp (-(x - y) ^ 2 / (2 * a ^ 2))

/-- Probability of death rather than dormancy at a competition event.
For `q = 1 / p²`, dormancy has exponent `r = 2`; `q = 0` removes dormancy. -/
noncomputable def competitionDeathProbability (q x : ℝ) : ℝ := Real.exp (-q * x ^ 2 / 2)

/-- Active monomorphic equilibrium, with dormant death zero. -/
noncomputable def activeMonomorphic (b q x : ℝ) : ℝ := birth b x / competitionDeathProbability q x

/-- Resident-first invasion fitness, using the existing singular-strategy convention. -/
noncomputable def invasionFitness (b a q x y : ℝ) : ℝ :=
  birth b y - competition a y x * activeMonomorphic b q x * competitionDeathProbability q y

/-- Ecological equilibrium potential for a finite list of distinct traits.
Its nonnegative minimizer solves the active equilibrium complementarity equations;
dormant densities are `(1 - competitionDeathProbability q x) * n * competitionLoad / σ`. -/
noncomputable def equilibriumPotential (b a q : ℝ) (s : List ℝ)
    (n : Fin s.length → ℝ) : ℝ :=
  (∑ i, ∑ j, n i * competition a (s.get i) (s.get j) * n j) / 2 -
    ∑ i, activeMonomorphic b q (s.get i) * n i

/-- Select a nonnegative minimizer, using zero when none exists.
For distinct traits and positive Gaussian width the minimizer exists and is unique. -/
noncomputable def equilibrium (b a q : ℝ) (s : List ℝ) : Fin s.length → ℝ := by
  classical
  exact if h : ∃ n : Fin s.length → ℝ,
      (∀ i, 0 ≤ n i) ∧ IsMinOn (equilibriumPotential b a q s) {n | ∀ i, 0 ≤ n i} n then
    h.choose else fun _ => 0

/-- Retain the positive-density traits in the saturated ecological equilibrium. -/
noncomputable def settledTraits (b a q : ℝ) (s : List ℝ) : List ℝ := by
  classical
  let t := s.dedup
  exact ((List.ofFn fun i : Fin t.length => (t.get i, equilibrium b a q t i)).filter
    (fun z => 0 < z.2)).map Prod.fst

/-- Gaussian mutation steps conditioned on the unscaled offspring lying in `[-2,2]`,
as required by the compact-trait mutation-kernel hypothesis. -/
noncomputable def mutationLaw (ρ : ℝ≥0) (x : ℝ) : Measure ℝ :=
  let μ := (gaussianReal 0 (ρ ^ 2)).restrict (Set.Icc (-2 - x) (2 - x))
  (μ Set.univ)⁻¹ • μ

/-- Birth-mutation intensity for a resident in a polymorphic equilibrium. -/
noncomputable def mutationIntensity (b a q m : ℝ) (s : List ℝ) (i : Fin s.length) : ℝ :=
  m * birth b (s.get i) * equilibrium b a q s i

/-- One mutation attempt in the limiting polymorphic evolution sequence, including failed
invasions as self transitions. Holding times do not affect the branching event. Mutations occur
only at active births, their step is `ε * h`, and survival is the positive invasion fitness
divided by the mutant birth rate. -/
noncomputable def mutationStep (b a q m : ℝ) (ρ : ℝ≥0) (ε : ℝ)
    (s : List ℝ) : Measure (List ℝ) := by
  classical
  let total := ∑ i, mutationIntensity b a q m s i
  exact if 0 < total then
    ∑ i : Fin s.length, ENNReal.ofReal (mutationIntensity b a q m s i / total) •
      (mutationLaw ρ (s.get i)).bind (fun h =>
        let y := s.get i + ε * h
        let f := birth b y - competitionDeathProbability q y *
          ∑ j, competition a y (s.get j) * equilibrium b a q s j
        let u := max 0 (min 1 (f / birth b y))
        ENNReal.ofReal u • Measure.dirac (settledTraits b a q (s ++ [y])) +
          ENNReal.ofReal (1 - u) • Measure.dirac s)
  else Measure.dirac s

/-- The law of the mutation-attempt skeleton of the PES. The joint-law identity conditions
on the entire finite history, specifying the Markov transition rather than only its marginals.
States list distinct surviving traits in `[-2,2]`; initial populations are monomorphic
ecological equilibria. -/
def IsPolymorphicEvolutionSequence (P : Measure (ℕ → List ℝ)) (b a q m : ℝ)
    (ρ : ℝ≥0) (ε x : ℝ) : Prop :=
  IsProbabilityMeasure P ∧
  (∀ᵐ z ∂P, z 0 = [x] ∧ ∀ n, (z n).Nodup ∧ ∀ y ∈ z n, y ∈ Set.Icc (-2) 2) ∧
  (∀ n : ℕ,
    Measure.map (fun z : ℕ → List ℝ => (fun i : Fin (n + 1) => z i, z (n + 1))) P =
      (Measure.map (fun z : ℕ → List ℝ => fun i : Fin (n + 1) => z i) P).bind
        (fun h => (mutationStep b a q m ρ ε (h ⟨n, Nat.lt_succ_self n⟩)).map
          (fun s => (h, s))))

/-- The canonical equation's velocity, with the positive-part convention of the source. -/
noncomputable def canonicalVelocity (b a q m : ℝ) (ρ : ℝ≥0) (x : ℝ) : ℝ :=
  ∫ h, h * max 0 (h * (m * activeMonomorphic b q x *
    fitnessGradient (invasionFitness b a q) x)) ∂mutationLaw ρ x

/-- A solution of the canonical equation on nonnegative time, starting at `x`. -/
def IsCanonicalTrajectory (b a q m : ℝ) (ρ : ℝ≥0) (x : ℝ) (c : ℝ → ℝ) : Prop :=
  c 0 = x ∧ ∀ t : ℝ, 0 ≤ t → c t ∈ Set.Icc (-2) 2 ∧
    HasDerivAt c (canonicalVelocity b a q m ρ (c t)) t

/-- Binary `η`-branching at zero: a monomorphic population becomes dimorphic with diameter
greater than `η/2`, while its support remains in `[-η,η]`, has at most two traits, and has
nondecreasing diameter. This is the mutation-skeleton form of Champagnat–Méléard,
Definition 4.9; positive holding times permit the initial index to be zero. -/
def Branches (η : ℝ) (z : ℕ → List ℝ) : Prop :=
  ∃ n₁ n₂ : ℕ, n₁ < n₂ ∧ (z n₁).length = 1 ∧ (z n₂).length = 2 ∧
    η / 2 < Metric.diam {x | x ∈ z n₂} ∧
    (∀ n ∈ Set.Icc n₁ n₂, (z n).length ≤ 2 ∧ ∀ x ∈ z n, x ∈ Set.Icc (-η) η) ∧
    MonotoneOn (fun n => Metric.diam {x | x ∈ z n}) (Set.Icc n₁ n₂)

/-- Almost-sure branching for every sufficiently small neighborhood and mutation scale,
with existence of the PES law started at a specified monomorphic resident. -/
def BranchesLocally (b a q m : ℝ) (ρ : ℝ≥0) (x : ℝ) : Prop :=
  ∃ η₀ > 0, ∀ η : ℝ, 0 < η → η < η₀ → ∃ ε₀ > 0, ∀ ε : ℝ,
    0 < ε → ε < min ε₀ 1 →
      (∃ P : Measure (ℕ → List ℝ), IsPolymorphicEvolutionSequence P b a q m ρ ε x) ∧
      (∀ P : Measure (ℕ → List ℝ),
        IsPolymorphicEvolutionSequence P b a q m ρ ε x → P {z | Branches η z} = 1)

/-- **Evolutionary branching with competition-induced dormancy**, for exponent `r = 2`.
Birth and competition have Gaussian widths `b` and `a`; with dormancy width `p`, its probability is
`1 - exp(-x²/(2*p²))`, natural and dormant mortality vanish, and resuscitation is the
positive constant `σ`. Mutation occurs only at active births with constant factor `m`
and positive Gaussian step scale `ρ`. The compact-trait boundary convention is explicit
in `mutationLaw`, as in the micro-model's requirement that mutant traits belong to `[-2,2]`.

If `1/p² < 1/b²`, zero is singular and nearby canonical trajectories exist and converge to
zero. If additionally `1/a² - 1/b² + 1/p² > 0`, the limiting polymorphic evolution sequence
branches there almost surely at all sufficiently small neighborhood and mutation scales.
Without dormancy the criterion is `1/a² - 1/b² > 0`, equivalently `a < b`; its parameter
range is a proper subset of the dormancy range. The PES is the many-particle, rare-mutation limit.

Sources: J. Blath, T. Paul, A. Tóbiás and M. Wilke Berenguer, "The impact of dormancy on
evolutionary branching", Theoretical Population Biology 156 (2024), 66–76,
https://doi.org/10.1016/j.tpb.2024.02.003; arXiv:2209.01792v1, Sections 2.2–2.3 and
Theorem 3.1, https://doi.org/10.48550/arXiv.2209.01792. Branching event: N. Champagnat
and S. Méléard, "Polymorphic evolution sequence and evolutionary branching", Probability
Theory and Related Fields 151 (2011), 45–94, Definition 4.9 and Theorem 4.10. -/
theorem_wanted branching_of_competition_induced_dormancy
    (b a p σ m : ℝ) (ρ : ℝ≥0) (hb : 0 < b) (ha : 0 < a) (hp : 0 < p)
    (hσ : 0 < σ) (hm : 0 < m) (hm₁ : m ≤ 1) (hρ : 0 < ρ)
    (hstable : 1 / p ^ 2 < 1 / b ^ 2) :
    IsSingular (invasionFitness b a (1 / p ^ 2)) 0 ∧
    syy (invasionFitness b a (1 / p ^ 2)) 0 0 =
      1 / a ^ 2 - 1 / b ^ 2 + 1 / p ^ 2 ∧
    (∃ δ > 0, δ < 2 ∧ ∀ x : ℝ, |x| < δ →
      (∃ c : ℝ → ℝ, IsCanonicalTrajectory b a (1 / p ^ 2) m ρ x c) ∧
      (∀ c : ℝ → ℝ, IsCanonicalTrajectory b a (1 / p ^ 2) m ρ x c →
        Tendsto c atTop (𝓝 0)) ∧
      (0 < 1 / a ^ 2 - 1 / b ^ 2 + 1 / p ^ 2 →
        BranchesLocally b a (1 / p ^ 2) m ρ x)) ∧
    (0 < 1 / a ^ 2 - 1 / b ^ 2 ↔ a < b) ∧
    (0 < 1 / a ^ 2 - 1 / b ^ 2 →
      ∃ δ > 0, ∀ x : ℝ, |x| < δ → BranchesLocally b a 0 m ρ x) ∧
    {a' : ℝ | 0 < a' ∧ 0 < 1 / a' ^ 2 - 1 / b ^ 2} ⊂
      {a' : ℝ | 0 < a' ∧ 0 < 1 / a' ^ 2 - 1 / b ^ 2 + 1 / p ^ 2}

end WantedExt.Biology.CompetitionInducedDormancyBranchingWanted
