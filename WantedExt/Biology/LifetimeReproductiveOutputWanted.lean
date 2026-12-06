/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Data.Nat.Choose.Basic

@[expose] public section

namespace WantedExt.Biology.LifetimeReproductiveOutputWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- A trajectory records the current state and the reward on the next transition.
Living and dead states are indexed by the two summands, respectively. -/
abbrev RewardPath (τ α : ℕ) := ℕ → (Fin τ ⊕ Fin α) × ℝ

/-- Complexification gives the usual spectral radius of a real matrix. -/
noncomputable def matrixRadius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ≥0∞ :=
  spectralRadius ℂ (A.map Complex.ofReal)

/-- Finite path probabilities specify the column-oriented Markov law and independent
transition-conditional reward draws. The reward at time `t` belongs to the transition
from `x t.castSucc` to `x t.succ`, including a transition into a dead state. -/
def IsRewardProcess {τ α : ℕ}
    (P : Matrix (Fin τ ⊕ Fin α) (Fin τ ⊕ Fin α) ℝ)
    (q : Matrix (Fin τ ⊕ Fin α) (Fin τ ⊕ Fin α) (Measure ℝ))
    (μ : Fin τ → Measure (RewardPath τ α)) : Prop :=
  (∀ i j, IsProbabilityMeasure (q i j)) ∧
  (∀ j, IsProbabilityMeasure (μ j)) ∧
  (∀ i a, q i (Sum.inr a) = Measure.dirac 0) ∧
  (∀ k : ℕ, 1 ≤ k → ∀ i j,
    Integrable (fun r : ℝ => r ^ k) (q i (Sum.inl j))) ∧
  (∀ (j : Fin τ) (n : ℕ) (x : Fin (n + 1) → Fin τ ⊕ Fin α)
      (B : Fin n → Set ℝ), (∀ t, MeasurableSet (B t)) →
    μ j {ω | (∀ t : Fin (n + 1), (ω t.val).1 = x t) ∧
      (∀ t : Fin n, (ω t.val).2 ∈ B t)} =
      (if x 0 = Sum.inl j then 1 else 0) *
        ∏ t : Fin n, ENNReal.ofReal (P (x t.succ) (x t.castSucc)) *
          q (x t.succ) (x t.castSucc) (B t))

/-- Rewards are stopped after death; the reward on the fatal transition is retained. -/
def collectedReward {τ α : ℕ} (ω : RewardPath τ α) (t : ℕ) : ℝ :=
  match (ω t).1 with
  | Sum.inl _ => (ω t).2
  | Sum.inr _ => 0

/-- Actual lifetime output. Almost-sure absorption makes this a finite sum almost surely.
On trajectories with a nonsummable reward sequence, `tsum` is totalized to zero. -/
noncomputable def lifetimeOutput {τ α : ℕ} (ω : RewardPath τ α) : ℝ :=
  ∑' t, collectedReward ω t

/-- Raw moments of the actual accumulated lifetime output, indexed by starting state. -/
noncomputable def lifetimeMoments {τ α : ℕ}
    (μ : Fin τ → Measure (RewardPath τ α)) (k : ℕ) : Fin τ → ℝ :=
  fun j => ∫ ω, lifetimeOutput ω ^ k ∂μ j

/-- Transition reward moments, with destination index first. -/
noncomputable def rewardMoments {τ α : ℕ}
    (q : Matrix (Fin τ ⊕ Fin α) (Fin τ ⊕ Fin α) (Measure ℝ))
    (k : ℕ) : Matrix (Fin τ ⊕ Fin α) (Fin τ ⊕ Fin α) ℝ :=
  fun i j => ∫ r, r ^ k ∂q i j

/-- Moments of lifetime reproductive output for a finite absorbing Markov reward process.
The first-moment formula and binomial recurrence include rewards on fatal transitions.
Variance, coefficient of variation, Crow's opportunity for selection, and skewness are
computed from actual lifetime output. The diagonal-inverse CV formula requires every
starting-state mean to be nonzero; skewness requires positive variance at the given state.

The finite reward moments implicit in the sources' moment calculations are made explicit
as integrability of every positive integer power under each living-source reward law.
Both the living and dead index sets are nonempty. Reward laws may be real-valued; the
single-newborn offspring refinement additionally requires nonnegative fecundities.
The demographic projection matrix in that refinement is `A = U + F`.

The final two existential clauses express failure of a universal equality with the net
reproductive rate: immediate-death models with two offspring stages or a different reward
currency provide counterexamples. They do not assert that the quantities always differ.

Sources: H. Caswell, "Beyond R0: demographic models for variability of lifetime reproductive
output", PLoS ONE 6(6) (2011), e20809, Analysis and Proposition 1, Eqs. (10)–(13),
https://doi.org/10.1371/journal.pone.0020809; S. F. van Daalen and H. Caswell,
"Lifetime reproductive output: individual stochasticity, variance, and sensitivity analysis",
Theoretical Ecology 10 (2017), 355–374, Theorem 1, Eqs. (2)–(4), (10)–(24),
https://doi.org/10.1007/s12080-017-0335-2. -/
theorem_wanted lifetime_reproductive_output_moments
    (τ α : ℕ) (hτ : 0 < τ) (hα : 0 < α)
    (U : Matrix (Fin τ) (Fin τ) ℝ) (M : Matrix (Fin α) (Fin τ) ℝ)
    (hP : Matrix.fromBlocks U 0 M 1 ∈ Matrix.colStochastic ℝ (Fin τ ⊕ Fin α))
    (hU : matrixRadius U < 1)
    (q : Matrix (Fin τ ⊕ Fin α) (Fin τ ⊕ Fin α) (Measure ℝ))
    (μ : Fin τ → Measure (RewardPath τ α))
    (hprocess : IsRewardProcess (Matrix.fromBlocks U 0 M 1) q μ) :
    let P := Matrix.fromBlocks U 0 M 1
    let Z : Matrix (Fin τ) (Fin τ ⊕ Fin α) ℝ :=
      fun i s => match s with
      | Sum.inl j => if i = j then 1 else 0
      | Sum.inr _ => 0
    let R := rewardMoments q
    let livingR := fun k => Z * R k * Z.transpose
    let N := (1 - U)⁻¹
    let ρ := lifetimeMoments μ
    let V := fun j => variance lifetimeOutput (μ j)
    let CV := fun j => Real.sqrt (V j) / ρ 1 j
    let I := fun j => V j / (ρ 1 j) ^ 2
    let Sk := fun j => (∫ ω, (lifetimeOutput ω - ρ 1 j) ^ 3 ∂μ j) /
      Real.rpow (V j) (3 / 2 : ℝ)
    (∀ j, ∀ᵐ ω ∂μ j, ∃ t a, (ω t).1 = Sum.inr a) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ j, Integrable (fun ω => lifetimeOutput ω ^ k) (μ j)) ∧
    ((1 - U) * N = 1 ∧ N * (1 - U) = 1) ∧
    (ρ 1 = N.transpose.mulVec (Z.mulVec ((P ⊙ R 1).transpose.mulVec 1))) ∧
    (∀ m : ℕ, 1 ≤ m →
      ρ m = N.transpose.mulVec
        (Z.mulVec ((P ⊙ R m).transpose.mulVec 1) +
          ∑ k ∈ Finset.Icc 1 (m - 1),
            (m.choose k : ℝ) • ((U ⊙ livingR (m - k)).transpose.mulVec (ρ k)))) ∧
    (V = ρ 2 - ρ 1 * ρ 1) ∧
    ((∀ j, ρ 1 j ≠ 0) →
      CV = (Matrix.diagonal (ρ 1))⁻¹.mulVec (fun j => Real.sqrt (V j))) ∧
    (∀ j, ρ 1 j ≠ 0 → I j = CV j * CV j) ∧
    (∀ j, 0 < V j →
      Sk j = (ρ 3 j - 3 * ρ 2 j * ρ 1 j + 2 * (ρ 1 j) ^ 3) *
        Real.rpow (V j) (-3 / 2 : ℝ)) ∧
    (∀ (newborn : Fin τ) (f : Fin τ → ℝ) (F : Matrix (Fin τ) (Fin τ) ℝ),
      (∀ j, 0 ≤ f j) → F = Matrix.vecMulVec (Pi.single newborn 1) f →
      R 1 = (fun _ s => Sum.elim f (fun _ => 0) s) →
      ρ 1 = N.transpose.mulVec f ∧
      ρ 1 newborn = dotProduct f (N.mulVec (Pi.single newborn 1)) ∧
      ENNReal.ofReal (ρ 1 newborn) = matrixRadius (F * N) ∧
      ENNReal.ofReal (ρ 1 newborn) = matrixRadius (F * (1 - U)⁻¹)) ∧
    (let P₂ : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) ℝ :=
       Matrix.fromBlocks 0 0 (fun _ _ => 1) 1
     let F₂ : Matrix (Fin 2) (Fin 2) ℝ :=
       Matrix.diagonal (fun j => if j = 0 then 1 else 2)
     ∃ (q₂ : Matrix (Fin 2 ⊕ Fin 1) (Fin 2 ⊕ Fin 1) (Measure ℝ))
       (μ₂ : Fin 2 → Measure (RewardPath 2 1)),
       IsRewardProcess P₂ q₂ μ₂ ∧
       (∀ i j, rewardMoments q₂ 1 i (Sum.inl j) = ∑ a, F₂ a j) ∧
       lifetimeMoments μ₂ 1 0 = 1 ∧ matrixRadius F₂ = 2 ∧
       ENNReal.ofReal (lifetimeMoments μ₂ 1 0) ≠ matrixRadius F₂) ∧
    (let P₁ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
       Matrix.fromBlocks 0 0 (fun _ _ => 1) 1
     let F₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
     ∃ (q₁ : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) (Measure ℝ))
       (μ₁ : Fin 1 → Measure (RewardPath 1 1)),
       IsRewardProcess P₁ q₁ μ₁ ∧
       (∀ i j, rewardMoments q₁ 1 i (Sum.inl j) = 2) ∧
       lifetimeMoments μ₁ 1 0 = 2 ∧ matrixRadius F₁ = 1 ∧
       ENNReal.ofReal (lifetimeMoments μ₁ 1 0) ≠ matrixRadius F₁)

end WantedExt.Biology.LifetimeReproductiveOutputWanted
