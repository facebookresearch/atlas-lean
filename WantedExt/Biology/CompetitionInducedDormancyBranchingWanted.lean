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

/-- The Gaussian birth rate $\lambda_b(x) = \exp(-x^2/(2b^2))$ with width $b$; natural mortality
is zero. -/
noncomputable def birth (b x : ℝ) : ℝ := Real.exp (-x ^ 2 / (2 * b ^ 2))

/-- The Gaussian competition kernel $\alpha_a(x, y) = \exp(-(x - y)^2/(2a^2))$ with width $a$. -/
noncomputable def competition (a x y : ℝ) : ℝ :=
  Real.exp (-(x - y) ^ 2 / (2 * a ^ 2))

/-- The probability $\exp(-q x^2/2)$ of death rather than dormancy at a competition event, a
probability for $q \ge 0$. For $q = 1/p^2$ dormancy has exponent $r = 2$; $q = 0$ removes
dormancy. -/
noncomputable def competitionDeathProbability (q x : ℝ) : ℝ := Real.exp (-q * x ^ 2 / 2)

/-- The active monomorphic equilibrium density $\bar n(x) = \lambda_b(x)/\exp(-q x^2/2)$, with
dormant death zero. -/
noncomputable def activeMonomorphic (b q x : ℝ) : ℝ := birth b x / competitionDeathProbability q x

/-- The invasion fitness of a mutant $y$ against a resident $x$, resident first:
$f(x, y) = \lambda_b(y) - \alpha_a(y, x)\,\bar n(x)\exp(-q y^2/2)$. -/
noncomputable def invasionFitness (b a q x y : ℝ) : ℝ :=
  birth b y - competition a y x * activeMonomorphic b q x * competitionDeathProbability q y

/-- The ecological equilibrium potential of densities $n$ on a finite list of traits
$x_1, \dots, x_k$:
$\frac12 \sum_{i,j} n_i\,\alpha_a(x_i, x_j)\,n_j - \sum_i \bar n(x_i)\,n_i$. -/
noncomputable def equilibriumPotential (b a q : ℝ) (s : List ℝ)
    (n : Fin s.length → ℝ) : ℝ :=
  (∑ i, ∑ j, n i * competition a (s.get i) (s.get j) * n j) / 2 -
    ∑ i, activeMonomorphic b q (s.get i) * n i

/-- The equilibrium densities: a minimizer of the equilibrium potential over densities $n \ge 0$,
chosen when one exists, and $0$ when none exists. -/
noncomputable def equilibrium (b a q : ℝ) (s : List ℝ) : Fin s.length → ℝ := by
  classical
  exact if h : ∃ n : Fin s.length → ℝ,
      (∀ i, 0 ≤ n i) ∧ IsMinOn (equilibriumPotential b a q s) {n | ∀ i, 0 ≤ n i} n then
    h.choose else fun _ => 0

/-- The settled traits: merge repeated traits, then retain those with positive density in the
equilibrium. -/
noncomputable def settledTraits (b a q : ℝ) (s : List ℝ) : List ℝ := by
  classical
  let t := s.dedup
  exact ((List.ofFn fun i : Fin t.length => (t.get i, equilibrium b a q t i)).filter
    (fun z => 0 < z.2)).map Prod.fst

/-- The mutation-step law $M_x$ at a resident $x$: $N(0, \rho^2)$ conditioned on
$x + h \in [-2, 2]$, as required by the compact-trait mutation-kernel hypothesis. -/
noncomputable def mutationLaw (ρ : ℝ≥0) (x : ℝ) : Measure ℝ :=
  let μ := (gaussianReal 0 (ρ ^ 2)).restrict (Set.Icc (-2 - x) (2 - x))
  (μ Set.univ)⁻¹ • μ

/-- The birth-mutation intensity $m\,\lambda_b(x_i)\,n_i$ of resident $i$, with $n$ the equilibrium
densities of the traits. -/
noncomputable def mutationIntensity (b a q m : ℝ) (s : List ℝ) (i : Fin s.length) : ℝ :=
  m * birth b (s.get i) * equilibrium b a q s i

/-- One mutation attempt of the limiting polymorphic evolution sequence, failed invasions included
as self transitions. When the total intensity is positive, resident $i$ is chosen with
probability proportional to its intensity, a step $h$ is drawn from the mutation law at $x_i$,
and the mutant is $y = x_i + \varepsilon h$. With
$f = \lambda_b(y) - \exp(-q y^2/2) \sum_j \alpha_a(y, x_j)\,n_j$ and survival probability
$u = \min(1, \max(0, f/\lambda_b(y)))$, the new state is the settled traits of the residents
plus $y$ with probability $u$, and the state is kept otherwise. When the total intensity is
not positive, the state is kept. -/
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

/-- The law of the mutation-attempt skeleton of the PES: a probability law on paths of trait
lists that almost surely starts at $[x]$ and has states listing distinct traits in $[-2, 2]$,
and whose next state, given the whole history, has the law of the mutation step (with
$b, a, q, m, \rho, \varepsilon$) at the current state. -/
def IsPolymorphicEvolutionSequence (P : Measure (ℕ → List ℝ)) (b a q m : ℝ)
    (ρ : ℝ≥0) (ε x : ℝ) : Prop :=
  IsProbabilityMeasure P ∧
  (∀ᵐ z ∂P, z 0 = [x] ∧ ∀ n, (z n).Nodup ∧ ∀ y ∈ z n, y ∈ Set.Icc (-2) 2) ∧
  (∀ n : ℕ,
    Measure.map (fun z : ℕ → List ℝ => (fun i : Fin (n + 1) => z i, z (n + 1))) P =
      (Measure.map (fun z : ℕ → List ℝ => fun i : Fin (n + 1) => z i) P).bind
        (fun h => (mutationStep b a q m ρ ε (h ⟨n, Nat.lt_succ_self n⟩)).map
          (fun s => (h, s))))

/-- The velocity of the canonical equation,
$v(x) = \int h\,[h\,m\,\bar n(x)\,\partial_y f(x, x)]_+ \,dM_x(h)$, with $M_x$ the mutation law
at $x$ and $[\cdot]_+$ the positive part, following Blath, Paul, Tóbiás and Wilke Berenguer
(2024), Theorem 2.2 (numbering of arXiv:2209.01792v1). -/
noncomputable def canonicalVelocity (b a q m : ℝ) (ρ : ℝ≥0) (x : ℝ) : ℝ :=
  ∫ h, h * max 0 (h * (m * activeMonomorphic b q x *
    fitnessGradient (invasionFitness b a q) x)) ∂mutationLaw ρ x

/-- A solution $c$ of the canonical equation on nonnegative time, starting at $x$: $c(0) = x$
and, for every $t \ge 0$, $c(t) \in [-2, 2]$ and $c'(t) = v(c(t))$, with $v$ the canonical
velocity. -/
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

/-- Almost-sure branching at $0$ from the resident $x$: there is $\eta_0 > 0$ such that for every
$0 < \eta < \eta_0$ there is $\varepsilon_0 > 0$, which may depend on $\eta$, such that for every
$0 < \varepsilon < \min(\varepsilon_0, 1)$ a PES law started at the monomorphic resident $x$
exists, and every such law gives $\eta$-branching at zero with probability one. -/
def BranchesLocally (b a q m : ℝ) (ρ : ℝ≥0) (x : ℝ) : Prop :=
  ∃ η₀ > 0, ∀ η : ℝ, 0 < η → η < η₀ → ∃ ε₀ > 0, ∀ ε : ℝ,
    0 < ε → ε < min ε₀ 1 →
      (∃ P : Measure (ℕ → List ℝ), IsPolymorphicEvolutionSequence P b a q m ρ ε x) ∧
      (∀ P : Measure (ℕ → List ℝ),
        IsPolymorphicEvolutionSequence P b a q m ρ ε x → P {z | Branches η z} = 1)

/-- **Evolutionary branching with competition-induced dormancy**, for exponent `r = 2`.
Birth and competition have Gaussian widths `b` and `a`; with dormancy width `p`, its probability is
`1 - exp(-x²/(2*p²))`, natural and dormant mortality vanish, and resuscitation is the
positive constant `σ`. Mutation occurs only at active births with constant factor `m`,
`0 < m ≤ 1`, and positive Gaussian step scale `ρ`. The compact-trait boundary convention is explicit
in `mutationLaw`, as in the micro-model's requirement that mutant traits belong to `[-2,2]`.

If `1/p² < 1/b²`, zero is singular and nearby canonical trajectories exist and converge to
zero. If additionally `1/a² - 1/b² + 1/p² > 0`, the limiting polymorphic evolution sequence
branches there almost surely at all sufficiently small neighborhood and mutation scales.
Without dormancy the criterion is `1/a² - 1/b² > 0`, equivalently `a < b`; its parameter
range is a proper subset of the dormancy range. The PES models the many-particle, rare-mutation
limit.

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
