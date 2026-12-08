/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import MathlibExt.Probability.MarkovChainConstruction

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace MathlibExt.Economics.MarkovMultiplicativeProcessWithResetWanted

/-- **Positive sizes and growth factors.**
Strictly positive sizes and gross growth factors, with their Borel measurable space. -/
abbrev Positive := {s : ℝ // 0 < s}

/-- **State space of sizes and actual types.**
The size and actual type of the process, with $N$ types; $\mathrm{Fin}\,N$ relabels the types
$1, \dots, N$. -/
abbrev State (N : ℕ) := Positive × Fin N

/-- **Primitives of a Markov multiplicative process with reset.**
Proposal probabilities, survival probabilities, reset types and positive growth laws. -/
structure ResetData (N : ℕ) where
  proposal : Matrix (Fin N) (Fin N) ℝ
  proposal_stochastic : proposal ∈ Matrix.rowStochastic ℝ (Fin N)
  survival : Matrix (Fin N) (Fin N) ℝ
  survival_mem : ∀ n n', survival n n' ∈ Set.Icc 0 1
  resetTypes : ProbabilityMeasure (Fin N)
  growth : Fin N → Fin N → ProbabilityMeasure Positive

/-- **Growth of a positive size.**
Multiplication of a positive size by a positive growth factor. -/
def grow (g s : Positive) : Positive :=
  ⟨g.val * s.val, mul_pos g.property s.property⟩

/-- **Size after a reset.**
The size immediately after a reset. -/
def resetSize : Positive := ⟨1, zero_lt_one⟩

/-- **Transition kernel of a Markov multiplicative process with reset.**
The exact transition law, including the distinction between proposed and actual type. -/
noncomputable def IsResetKernel {N : ℕ} (d : ResetData N)
    (κ : Kernel (State N) (State N)) : Prop :=
  IsMarkovKernel κ ∧ ∀ (s : Positive) (n : Fin N) (B : Set (State N)),
    MeasurableSet B → κ (s, n) B =
      ∑ n', ENNReal.ofReal (d.proposal n n') *
        (ENNReal.ofReal (d.survival n n') *
            (d.growth n n' : Measure Positive) {g | (grow g s, n') ∈ B} +
          ENNReal.ofReal (1 - d.survival n n') *
            (d.resetTypes : Measure (Fin N)) {k | (resetSize, k) ∈ B})

/-- **Law of the Markov chain from an initial distribution.**
The canonical homogeneous Markov process law for a kernel and initial distribution. -/
noncomputable def processLaw {N : ℕ} (κ : Kernel (State N) (State N))
    [IsMarkovKernel κ] (μ : ProbabilityMeasure (State N)) :
    ProbabilityMeasure (ℕ → State N) :=
  ⟨MathlibExt.Probability.MarkovChainConstruction.markovChainMeasure κ
    (μ : Measure (State N)), inferInstance⟩

/-- **Growth-rate moments.**
Extended nonnegative real-power moments; divergent expectations remain infinite. -/
noncomputable def moment {N : ℕ} (d : ResetData N) (n n' : Fin N) (z : ℝ) : ℝ≥0∞ :=
  ∫⁻ g : Positive, ENNReal.ofReal (Real.rpow g.val z)
    ∂(d.growth n n' : Measure Positive)

/-- **Common finite-moment domain.**
The common domain on which every growth moment is finite. -/
def momentDomain {N : ℕ} (d : ResetData N) : Set ℝ :=
  {z | ∀ n n', moment d n n' z < ⊤}

/-- **Weighted moment matrix.**
The moment matrix, defined only on the common finite-moment domain. -/
noncomputable def momentMatrix {N : ℕ} (d : ResetData N) (z : momentDomain d) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun n n' => d.proposal n n' * d.survival n n' * (moment d n n' z.val).toReal

/-- **Spectral radius of the moment matrix.**
Spectral radius over the complex numbers, including nonreal eigenvalues. -/
noncomputable def momentSpectralRadius {N : ℕ} (d : ResetData N)
    (z : momentDomain d) : ℝ≥0∞ :=
  spectralRadius ℂ (fun n n' => (momentMatrix d z n n' : ℂ) :
    Matrix (Fin N) (Fin N) ℂ)

/-- **Assumption 1 of Beare and Toda.**
Assumption 1: irreducibility, a possible reset, and unit moments on unused edges. -/
def AssumptionOne {N : ℕ} (d : ResetData N) : Prop :=
  Matrix.IsIrreducible (fun n n' => d.proposal n n' * d.survival n n') ∧
    (∃ n n', 0 < d.proposal n n' ∧ d.survival n n' < 1) ∧
    (∀ n n', d.proposal n n' * d.survival n n' = 0 →
      ∀ z : ℝ, moment d n n' z = 1)

/-- **Subcritical exponents.**
Exponents in the common moment domain whose moment matrix has spectral radius below one. -/
def subcriticalDomain {N : ℕ} (d : ResetData N) : Set ℝ :=
  {z | ∃ hz : z ∈ momentDomain d, momentSpectralRadius d ⟨z, hz⟩ < 1}

/-- **Reset probability from a type.**
The probability of a reset conditional on the current actual type. -/
def resetProbability {N : ℕ} (d : ResetData N) (n : Fin N) : ℝ :=
  ∑ n', d.proposal n n' * (1 - d.survival n n')

/-- **Transition matrix of the actual type.**
The transition matrix of the actual type, including types drawn on reset. -/
noncomputable def actualTypeMatrix {N : ℕ} (d : ResetData N) :
    Matrix (Fin N) (Fin N) ℝ :=
  fun n k => d.proposal n k * d.survival n k +
    resetProbability d n * ((d.resetTypes : Measure (Fin N)) {k}).toReal

/-- **Stationary laws of size and type.**
A stationary one-time law of the size and actual type for the kernel. -/
noncomputable def IsStationaryLaw {N : ℕ} (κ : Kernel (State N) (State N))
    (μ : ProbabilityMeasure (State N)) : Prop :=
  (μ : Measure (State N)).bind κ = (μ : Measure (State N))

/-- **Actual-type marginal of a state law.**
The actual-type marginal probabilities of a one-time state law. -/
noncomputable def typeProbabilities {N : ℕ} (μ : ProbabilityMeasure (State N))
    (n : Fin N) : ℝ :=
  ((μ : Measure (State N)) {x | x.2 = n}).toReal

/-- **Stationary distributions of the actual type.**
A normalized nonnegative stationary distribution for the actual type-transition matrix. -/
def IsStationaryTypeDistribution {N : ℕ} (d : ResetData N) (p : Fin N → ℝ) : Prop :=
  (∀ n, 0 ≤ p n) ∧ (∑ n, p n) = 1 ∧
    ∀ k, ∑ n, p n * actualTypeMatrix d n k = p k

/-- **Average reset rate.**
The reset probability averaged over the actual-type distribution. -/
def resetRate {N : ℕ} (d : ResetData N) (p : Fin N → ℝ) : ℝ :=
  ∑ n, p n * resetProbability d n

/-- **Kernel and notation of the reset model.**
The transition kernel and notation of the definition page, constrained in the wanted type. -/
structure ResetModel (N : ℕ) (d : ResetData N) where
  kernel : Kernel (State N) (State N)
  moments : Fin N → Fin N → ℝ → ℝ≥0∞
  domain : Set ℝ
  matrix : momentDomain d → Matrix (Fin N) (Fin N) ℝ
  radius : momentDomain d → ℝ≥0∞
  assumption : Prop
  subcritical : Set ℝ
  q : Fin N → ℝ
  typeTransition : Matrix (Fin N) (Fin N) ℝ
  stationaryTypes : (Fin N → ℝ) → Prop
  rate : (Fin N → ℝ) → ℝ

/-- **Markov multiplicative process with reset.** For `N > 0`, the types are relabelled
as `Fin N`, with the discrete measurable space; sizes and growth factors are strictly
positive reals with their Borel measurable space. The proposal matrix is stochastic,
survival entries lie in `[0, 1]`, and reset types and growth factors have probability laws.

The requested bundle supplies a Markov kernel and the page's notation, each constrained
by its defining equation. Its kernel satisfies `IsResetKernel`: from `(s, n)` it proposes `n'`
with probability `proposal n n'`, then resets with probability `1 - survival n n'`
to size `1` and an independently drawn reset type; otherwise it keeps `n'` and
multiplies `s` by an independently drawn growth factor. `processLaw` uses the existing
canonical construction to give the homogeneous Markov chain for any initial law.

`moment`, `momentDomain`, `momentMatrix`, `momentSpectralRadius`, `AssumptionOne`
and `subcriticalDomain` define respectively the extended moments, common finite domain,
weighted moment matrix, spectral radius, the three clauses of Assumption 1 and the
subcritical domain. Assumption 1 is a separate condition, not required to define the process.
The matrix is defined only on the finite domain; its spectral radius is computed after
complexifying the real matrix. All real exponents, including negative ones, are allowed.

For every stationary state law, `typeProbabilities` is a stationary distribution for
`actualTypeMatrix`, which includes resets. `resetProbability` and `resetRate` give
`q_n` and `r = ∑ n, p_n q_n`. No existence of a stationary state law is asserted.

Source: B. K. Beare and A. A. Toda, "Determination of Pareto exponents in economic models
driven by Markov multiplicative processes", Econometrica 90(4):1811–1833 (2022),
https://doi.org/10.3982/ECTA17984, typeset journal article: Section 2, kernel (3);
Section 3, moments (7); Section 4, Assumption 1, the matrix (9), and stationary notation. -/
def_wanted markovMultiplicativeProcessWithReset (N : ℕ) [NeZero N] (d : ResetData N) :
    {m : ResetModel N d // IsResetKernel d m.kernel ∧
      m.moments = moment d ∧
      m.domain = momentDomain d ∧
      m.matrix = momentMatrix d ∧
      m.radius = momentSpectralRadius d ∧
      (m.assumption ↔ AssumptionOne d) ∧
      m.subcritical = subcriticalDomain d ∧
      m.q = resetProbability d ∧
      m.typeTransition = actualTypeMatrix d ∧
      (∀ p : Fin N → ℝ, m.stationaryTypes p ↔ IsStationaryTypeDistribution d p) ∧
      (∀ μ : ProbabilityMeasure (State N), IsStationaryLaw m.kernel μ →
        m.stationaryTypes (typeProbabilities μ)) ∧
      m.rate = resetRate d}

end MathlibExt.Economics.MarkovMultiplicativeProcessWithResetWanted
