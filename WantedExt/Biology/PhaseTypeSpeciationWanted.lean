/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Basic

/-!
# Branch-length likelihood under phase-type waiting times to speciation

A tree grows by symmetric speciation without extinction; each lineage waits an
independent phase-type time until it splits into two new lineages. An internal
branch contributes the waiting-time density of its length and a pendant branch
the survival probability of its length.
-/

@[expose] public section

namespace WantedExt.Biology.PhaseTypeSpeciationWanted

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators Nat ENNReal

/-- Exit-rate vector `q = -Q 1`: the `i`-th entry is the total rate of leaving
transient phase `i` for the absorbing state. The source assumes `Q` is a valid
subgenerator (nonnegative off-diagonal entries, nonpositive row sums); the
formula is totalized for all real matrices. -/
noncomputable def phaseExitRates {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) :
    Fin n → ℝ :=
  fun i => -∑ j, Q i j

/-- Phase-type density `f(z) = α e^{Qz} q` at waiting time `z` (Definitions 1-2:
absorption-time density of the chain with initial vector `α` and subgenerator
`Q`). Here `NormedSpace.exp` applied to a matrix is the matrix exponential. -/
noncomputable def phaseTypeDensity {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) : ℝ :=
  α ⬝ᵥ (NormedSpace.exp (z • Q) *ᵥ phaseExitRates Q)

/-- Phase-type survival function `S(z) = α e^{Qz} 1` at waiting time `z`
(Definitions 1-2: one minus the absorption-time distribution function). -/
noncomputable def phaseTypeSurvival {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) : ℝ :=
  α ⬝ᵥ (NormedSpace.exp (z • Q) *ᵥ fun _ => 1)

/-- Phase-type distribution function `F(z) = 1 - α e^{Qz} 1` (Definitions 1-2). -/
noncomputable def phaseTypeCDF {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (z : ℝ) : ℝ :=
  1 - phaseTypeSurvival α Q z

/-- Phase-type mean waiting time `E(Z) = -α Q⁻¹ 1` (Definitions 1-2), using the
nonsingular inverse (zero when `Q` is singular). -/
noncomputable def phaseTypeMean {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  -(α ⬝ᵥ (Q⁻¹ *ᵥ fun _ => 1))

/-- A stochastic initial vector: nonnegative entries summing to one
(Definitions 1-2: initial law on the transient phases). -/
def IsStochasticVector {n : ℕ} (α : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ α i) ∧ ∑ i, α i = 1

/-- A transient subgenerator (Definition 1): nonnegative off-diagonal entries,
strictly negative diagonal entries, and nonpositive row sums (so the exit-rate
vector `q = -Q 1` is nonnegative). -/
def IsTransientSubgenerator {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, i ≠ j → 0 ≤ Q i j) ∧ (∀ i, Q i i < 0) ∧ (∀ i, ∑ j, Q i j ≤ 0)

/-- Valid phase-type representation (Definitions 1-2): a stochastic initial
vector, a transient subgenerator, an invertible `Q` (so the mean formula
applies), and eventual absorption with probability one (the survival function
tends to zero). -/
def IsValidPH {n : ℕ} (α : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) :
    Prop :=
  IsStochasticVector α ∧ IsTransientSubgenerator Q ∧ IsUnit Q.det ∧
    Tendsto (fun z : ℝ => phaseTypeSurvival α Q z) atTop (𝓝 0)

/-- Coxian representation (Definition 2): `α = (1, 0, …, 0)` and bidiagonal `Q`
with `Q_{ii} = -rate i` for positive rates and
`Q_{i,i+1} = nextProb i * rate i` for `0 < nextProb ≤ 1` on phases that have a
successor; all other entries are zero. The chain moves through phases in order
and may exit early from any phase. -/
def IsCoxian {n : ℕ} (α : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (rate nextProb : Fin n → ℝ) : Prop :=
  (∀ i, α i = if i.val = 0 then 1 else 0) ∧
  (∀ i j, Q i j = if i = j then -(rate i)
    else if j.val = i.val + 1 then nextProb i * rate i else 0) ∧
  (∀ i, 0 < rate i) ∧
  ∀ i, i.val + 1 < n → 0 < nextProb i ∧ nextProb i ≤ 1

/-- Rooted full binary speciation tree. Each `stem` is the length of the branch
above that node: the root stem is the root branch, stems above leaves are
pendant branches, and stems above internal nodes are internal branches. The
source works with positive branch lengths (see `HasPositiveBranches`). -/
inductive SpeciationTree where
  | leaf (stem : ℝ) : SpeciationTree
  | node (stem : ℝ) (left right : SpeciationTree) : SpeciationTree

/-- Lengths of the internal branches: stems above internal nodes, root stem
included. -/
def internalBranches : SpeciationTree → List ℝ
  | .leaf _ => []
  | .node s l r => s :: internalBranches l ++ internalBranches r

/-- Lengths of the pendant branches: stems above leaves. -/
def pendantBranches : SpeciationTree → List ℝ
  | .leaf s => [s]
  | .node _ l r => pendantBranches l ++ pendantBranches r

/-- All branch lengths are positive (Theorem 1: the source works with positive
waiting-time observations). -/
def HasPositiveBranches : SpeciationTree → Prop
  | .leaf s => 0 < s
  | .node s l r => 0 < s ∧ HasPositiveBranches l ∧ HasPositiveBranches r

/-- The phase-type waiting-time law on `ℝ`: Lebesgue measure with density
`phaseTypeDensity α Q` on `[0, ∞)` and zero elsewhere. The wanted theorem
identifies its distribution function, survival function, density and mean with the
matrix-exponential formulas. In the source (Theorem 1) these formulas describe the
absorption time `Z ~ PH(α, Q)` of a continuous-time Markov chain; that
identification is not stated here. -/
noncomputable def phaseTypeMeasure {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) : Measure ℝ :=
  volume.withDensity fun z => if 0 ≤ z then ENNReal.ofReal (phaseTypeDensity α Q z) else 0

/-- The density of a real law at `b`, as the derivative of its distribution
function `z ↦ μ.real (Set.Iic z)`. For the phase-type law at a positive `b`
this is the waiting-time density (Definitions 1-2). -/
noncomputable def measureDensity (μ : Measure ℝ) (b : ℝ) : ℝ :=
  deriv (fun z => μ.real (Set.Iic z)) b

/-- Branch-length likelihood of a tree: an internal stem contributes the
phase-type density of its length and a pendant stem the survival probability of
its length (Theorem 1, Eqs. (14)-(17)). -/
noncomputable def treeLikelihood {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) : SpeciationTree → ℝ
  | .leaf s => phaseTypeSurvival α Q s
  | .node s l r =>
    phaseTypeDensity α Q s * treeLikelihood α Q l * treeLikelihood α Q r

/-- Branch-length likelihood from a waiting-time law `μ`: an internal stem
contributes the law's density (`measureDensity`) at its length and a pendant
stem the law's tail probability `μ.real (Set.Ioi s)` (censoring: the pendant
waiting time exceeds its observed length). The wanted theorem
`phaseType_branchLength_likelihood` states that, under `IsValidPH` with
`μ = phaseTypeMeasure α Q`, this equals `treeLikelihood` for a tree with positive
branches (`HasPositiveBranches`); this definition does not state it. -/
noncomputable def treeLikelihoodFromMeasure (μ : Measure ℝ) :
    SpeciationTree → ℝ
  | .leaf s => μ.real (Set.Ioi s)
  | .node s l r =>
    measureDensity μ s * treeLikelihoodFromMeasure μ l *
      treeLikelihoodFromMeasure μ r

/-- The tip-counting factor `(ℓ - 1)!` where `ℓ` is the number of pendant
branches (Eq. (15): the number of distinct tip labelings when tip permutations
are counted). -/
def tipPermutationCount (T : SpeciationTree) : ℕ :=
  ((pendantBranches T).length - 1)!

/-- Branch-length likelihood with tip permutations counted: the tip-counting
factor times the base likelihood (Eq. (15)). -/
noncomputable def treeLikelihoodCountedTips {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (T : SpeciationTree) : ℝ :=
  (tipPermutationCount T : ℝ) * treeLikelihood α Q T

/-- Joint likelihood of a forest of independent trees: the product of the tree
likelihoods (Section 2.4: independent trees multiply). -/
noncomputable def forestLikelihood {n : ℕ} (α : Fin n → ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (F : List SpeciationTree) : ℝ :=
  (F.map (treeLikelihood α Q)).prod

/-- Joint likelihood of a forest from a waiting-time law: the product of the
measure-based tree likelihoods. The wanted theorem
`phaseType_branchLength_likelihood` states that, under `IsValidPH` with
`μ = phaseTypeMeasure α Q`, this equals `forestLikelihood` for a forest whose trees all
have positive branches (independent trees multiply); this definition does not state it. -/
noncomputable def forestLikelihoodFromMeasure (μ : Measure ℝ)
    (F : List SpeciationTree) : ℝ :=
  (F.map (treeLikelihoodFromMeasure μ)).prod

/-- **Branch-length likelihood under phase-type waiting times to speciation.**
For `IsValidPH α Q`, the waiting-time law `phaseTypeMeasure` is a probability
measure with distribution function `phaseTypeCDF` and survival function
`phaseTypeSurvival` at nonnegative times, density `phaseTypeDensity` (as the derivative of
the distribution function at positive times) and mean `phaseTypeMean`.
For a tree `T` with positive branches, internal lengths `b₁, …, bₖ` and pendant
lengths `b̃₁, …, b̃ℓ` with `k = ℓ - 1`, the likelihood is
`∏ᵢ α e^{Qbᵢ} q × ∏ⱼ α e^{Qb̃ⱼ} 1`, identified with the measure-based likelihood
(densities and censored tail probabilities); with tip permutations counted it
is multiplied by `(ℓ - 1)!`. Independent trees multiply, and independent
pendant waiting times jointly survive with the product of survivals at nonnegative
lengths. Every
Coxian representation with positive rates is a valid phase-type representation,
and with one exponential phase (`Q = -λ`) the likelihood is the Yule
branch-length likelihood `∏ᵢ λ e^{-λbᵢ} ∏ⱼ e^{-λb̃ⱼ}`.

Source: A. C. Soewongsono, B. R. Holland, M. M. O'Reilly, "The shape of
phylogenies under phase-type distributed times to speciation and extinction",
Bulletin of Mathematical Biology 84(10) (2022) 118,
https://doi.org/10.1007/s11538-022-01072-w, PMCID PMC9474389, Definitions 1-2,
Theorem 1, Section 2.4, Eqs. (14)-(17). -/
public theorem_wanted phaseType_branchLength_likelihood {n : ℕ} (hn : 0 < n)
    (α : Fin n → ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (hPH : IsValidPH α Q)
    (T : SpeciationTree) (hT : HasPositiveBranches T)
    (F₁ F₂ : List SpeciationTree) :
    (∀ z : ℝ, 0 ≤ z → (phaseTypeMeasure α Q).real (Set.Iic z) =
      phaseTypeCDF α Q z)
    ∧ (∀ z : ℝ, 0 ≤ z → (phaseTypeMeasure α Q).real (Set.Ioi z) =
      phaseTypeSurvival α Q z)
    ∧ (∀ z : ℝ, 0 < z → measureDensity (phaseTypeMeasure α Q) z =
      phaseTypeDensity α Q z)
    ∧ ((∫ z : ℝ, z ∂(phaseTypeMeasure α Q)) = phaseTypeMean α Q)
    ∧ IsProbabilityMeasure (phaseTypeMeasure α Q)
    ∧ (treeLikelihood α Q T =
      ((internalBranches T).map (phaseTypeDensity α Q)).prod *
      ((pendantBranches T).map (phaseTypeSurvival α Q)).prod)
    ∧ ((internalBranches T).length + 1 = (pendantBranches T).length)
    ∧ (treeLikelihoodCountedTips α Q T = (tipPermutationCount T : ℝ) *
      (((internalBranches T).map (phaseTypeDensity α Q)).prod *
      ((pendantBranches T).map (phaseTypeSurvival α Q)).prod))
    ∧ (forestLikelihood α Q (F₁ ++ F₂) =
      forestLikelihood α Q F₁ * forestLikelihood α Q F₂)
    ∧ (treeLikelihoodFromMeasure (phaseTypeMeasure α Q) T =
      treeLikelihood α Q T)
    ∧ (∀ F : List SpeciationTree, (∀ T ∈ F, HasPositiveBranches T) →
      forestLikelihoodFromMeasure (phaseTypeMeasure α Q) F =
      forestLikelihood α Q F)
    ∧ (∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (ℓ : ℕ) (W : Fin ℓ → Ω → ℝ)
      (b : Fin ℓ → ℝ),
      (∀ j, HasLaw (W j) (phaseTypeMeasure α Q) P) → iIndepFun W P →
      (∀ j, 0 ≤ b j) →
      P.real {ω | ∀ j, b j < W j ω} = ∏ j : Fin ℓ, phaseTypeSurvival α Q (b j))
    ∧ (∀ (m : ℕ), 0 < m → ∀ (αC : Fin m → ℝ)
      (QC : Matrix (Fin m) (Fin m) ℝ) (rate nextProb : Fin m → ℝ),
      IsCoxian αC QC rate nextProb → IsValidPH αC QC)
    ∧ (∀ (α₁ : Fin 1 → ℝ) (Q₁ : Matrix (Fin 1) (Fin 1) ℝ) (rate : ℝ)
      (nextProb : Fin 1 → ℝ),
      IsCoxian α₁ Q₁ (fun _ : Fin 1 => rate) nextProb →
      (∀ b : ℝ, 0 ≤ b → phaseTypeDensity α₁ Q₁ b =
        rate * Real.exp (-rate * b)
        ∧ phaseTypeSurvival α₁ Q₁ b = Real.exp (-rate * b))
      ∧ ∀ U : SpeciationTree, HasPositiveBranches U →
        treeLikelihood α₁ Q₁ U =
        ((internalBranches U).map
          (fun s => rate * Real.exp (-rate * s))).prod *
        ((pendantBranches U).map (fun s => Real.exp (-rate * s))).prod)

end WantedExt.Biology.PhaseTypeSpeciationWanted
