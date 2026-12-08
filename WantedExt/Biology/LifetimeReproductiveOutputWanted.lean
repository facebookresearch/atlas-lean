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
public import Domains.Biology.Epidemiology.NextGenerationMatrix

@[expose] public section

namespace WantedExt.Biology.LifetimeReproductiveOutputWanted

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- A trajectory records the current state and the reward on the next transition.
Living and dead states are indexed by the two summands, respectively. -/
abbrev RewardPath (τ α : ℕ) := ℕ → (Fin τ ⊕ Fin α) × ℝ

/-- `μ` is the law of a Markov reward process with transition matrix `P` (`P i j` the probability
of moving from `j` to `i`) and reward laws `q i j` on the transition from `j` to `i`, started in
each living state `j`. That is: (1) every `q i j` is a probability measure; (2) every `μ j` is a
probability measure; (3) `q i a` is the point mass at `0` for every dead state `a`, so the dead
collect nothing; (4) `r ↦ r^k` is integrable under `q i (inl j)` for every `k ≥ 1` and living `j`;
(5) for every `n`, states `x₀, …, x_n` and measurable `B₀, …, B_{n-1}`, the probability under `μ j`
that the path visits `x₀, …, x_n` and the reward at each step `t < n` lies in `B_t` is
`[x₀ = j] ∏_{t<n} P(x_{t+1}, x_t) q(x_{t+1}, x_t)(B_t)`. The reward at time `t` belongs to the
transition from `x_t` to `x_{t+1}`, including a transition into a dead state. -/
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

/-- The reward collected at time `t`: `r_t` if the state `x_t` of `ω t = (x_t, r_t)` is living, and
`0` if it is dead. Rewards stop after death; the reward on the fatal transition is kept. -/
def collectedReward {τ α : ℕ} (ω : RewardPath τ α) (t : ℕ) : ℝ :=
  match (ω t).1 with
  | Sum.inl _ => (ω t).2
  | Sum.inr _ => 0

/-- The lifetime output `∑_t collectedReward ω t` of a trajectory `ω`, the sum read as `0` when
the reward sequence is not summable. -/
noncomputable def lifetimeOutput {τ α : ℕ} (ω : RewardPath τ α) : ℝ :=
  ∑' t, collectedReward ω t

/-- The `k`-th raw moment `ρ_k(j) = ∫ L(ω)^k ∂μ_j` of the lifetime output `L`, for each living
starting state `j`. -/
noncomputable def lifetimeMoments {τ α : ℕ}
    (μ : Fin τ → Measure (RewardPath τ α)) (k : ℕ) : Fin τ → ℝ :=
  fun j => ∫ ω, lifetimeOutput ω ^ k ∂μ j

/-- The `k`-th reward moments `R_k(i, j) = ∫ r^k ∂q_{ij}` of the transition from `j` to `i`
(destination index first). -/
noncomputable def rewardMoments {τ α : ℕ}
    (q : Matrix (Fin τ ⊕ Fin α) (Fin τ ⊕ Fin α) (Measure ℝ))
    (k : ℕ) : Matrix (Fin τ ⊕ Fin α) (Fin τ ⊕ Fin α) ℝ :=
  fun i j => ∫ r, r ^ k ∂q i j

/-- **Moments of lifetime reproductive output.** For a finite absorbing Markov reward process,
almost every trajectory is absorbed, every power of the lifetime output is integrable, the
fundamental matrix `N = (1 − U)⁻¹` inverts `1 − U`, the first moment is
`ρ₁ = Nᵀ Z (P ∘ R₁)ᵀ 1`, and the raw moments satisfy the binomial recurrence
`ρ_m = Nᵀ [Z (P ∘ R_m)ᵀ 1 + ∑_{k=1}^{m-1} (m choose k) (U ∘ R̃_{m-k})ᵀ ρ_k]`, where `R_k` holds the
`k`-th reward moments and `R̃_k` their living block. Rewards on fatal transitions count.
Here the process has at least one living and at least one dead state (`0 < τ`, `0 < α`), the
column-stochastic transition matrix `P = [U 0; M 1]` has `ρ(U) < 1`, and every reward law out of
a living state has finite moments of every positive order.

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
    (hU : spectralRadius ℂ (U.map Complex.ofReal) < 1)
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
    (∀ j, ∀ᵐ ω ∂μ j, ∃ t a, (ω t).1 = Sum.inr a) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ j, Integrable (fun ω => lifetimeOutput ω ^ k) (μ j)) ∧
    ((1 - U) * N = 1 ∧ N * (1 - U) = 1) ∧
    (ρ 1 = N.transpose.mulVec (Z.mulVec ((P ⊙ R 1).transpose.mulVec 1))) ∧
    (∀ m : ℕ, 1 ≤ m →
      ρ m = N.transpose.mulVec
        (Z.mulVec ((P ⊙ R m).transpose.mulVec 1) +
          ∑ k ∈ Finset.Icc 1 (m - 1),
            (m.choose k : ℝ) • ((U ⊙ livingR (m - k)).transpose.mulVec (ρ k))))

/-- **Variance, coefficient of variation, Crow's index and skewness of lifetime reproductive
output.** For the same process, the variance of lifetime output from state `j` is
`V = ρ₂ − ρ₁²`; when every mean `ρ₁ j` is nonzero, the coefficient of variation is
`CV = diag(ρ₁)⁻¹ √V`; at a state with nonzero mean, Crow's opportunity for selection is
`I = CV²`; and at a state with positive variance, the skewness is
`(ρ₃ − 3 ρ₂ ρ₁ + 2 ρ₁³) V^(−3/2)`. All are computed from the actual lifetime output.
Here the process has at least one living and at least one dead state (`0 < τ`, `0 < α`), the
column-stochastic transition matrix `P = [U 0; M 1]` has `ρ(U) < 1`, and every reward law out of
a living state has finite moments of every positive order.

Sources: H. Caswell, "Beyond R0: demographic models for variability of lifetime reproductive
output", PLoS ONE 6(6) (2011), e20809, Analysis and Proposition 1, Eqs. (10)–(13),
https://doi.org/10.1371/journal.pone.0020809; S. F. van Daalen and H. Caswell,
"Lifetime reproductive output: individual stochasticity, variance, and sensitivity analysis",
Theoretical Ecology 10 (2017), 355–374, Theorem 1, Eqs. (2)–(4), (10)–(24),
https://doi.org/10.1007/s12080-017-0335-2. -/
theorem_wanted lifetime_reproductive_output_statistics
    (τ α : ℕ) (hτ : 0 < τ) (hα : 0 < α)
    (U : Matrix (Fin τ) (Fin τ) ℝ) (M : Matrix (Fin α) (Fin τ) ℝ)
    (hP : Matrix.fromBlocks U 0 M 1 ∈ Matrix.colStochastic ℝ (Fin τ ⊕ Fin α))
    (hU : spectralRadius ℂ (U.map Complex.ofReal) < 1)
    (q : Matrix (Fin τ ⊕ Fin α) (Fin τ ⊕ Fin α) (Measure ℝ))
    (μ : Fin τ → Measure (RewardPath τ α))
    (hprocess : IsRewardProcess (Matrix.fromBlocks U 0 M 1) q μ) :
    let ρ := lifetimeMoments μ
    let V := fun j => variance lifetimeOutput (μ j)
    let CV := fun j => Real.sqrt (V j) / ρ 1 j
    let I := fun j => V j / (ρ 1 j) ^ 2
    let Sk := fun j => (∫ ω, (lifetimeOutput ω - ρ 1 j) ^ 3 ∂μ j) /
      Real.rpow (V j) (3 / 2 : ℝ)
    (V = ρ 2 - ρ 1 * ρ 1) ∧
    ((∀ j, ρ 1 j ≠ 0) →
      CV = (Matrix.diagonal (ρ 1))⁻¹.mulVec (fun j => Real.sqrt (V j))) ∧
    (∀ j, ρ 1 j ≠ 0 → I j = CV j * CV j) ∧
    (∀ j, 0 < V j →
      Sk j = (ρ 3 j - 3 * ρ 2 j * ρ 1 j + 2 * (ρ 1 j) ^ 3) *
        Real.rpow (V j) (-3 / 2 : ℝ))

/-- **Mean lifetime reproductive output of a newborn and `R₀`.** For the same process, suppose
all offspring are born in the single stage `newborn`, with nonnegative fecundities `f`, so that
`F = e_newborn fᵀ`, and the mean reward of a transition out of living state `j` is `f j`. Then
`ρ₁ = Nᵀ f`, `ρ₁(newborn) = f · N e_newborn`, and `ρ₁(newborn) = R₀ = ρ(F N)` with
`N = (1 − U)⁻¹`, the basic reproduction number `R0 F (1 − U)` of the next-generation matrix.
Here the process has at least one living and at least one dead state (`0 < τ`, `0 < α`), the
column-stochastic transition matrix `P = [U 0; M 1]` has `ρ(U) < 1`, and every reward law out of
a living state has finite moments of every positive order.

Sources: H. Caswell, "Beyond R0: demographic models for variability of lifetime reproductive
output", PLoS ONE 6(6) (2011), e20809, Analysis and Proposition 1, Eqs. (10)–(13),
https://doi.org/10.1371/journal.pone.0020809; S. F. van Daalen and H. Caswell,
"Lifetime reproductive output: individual stochasticity, variance, and sensitivity analysis",
Theoretical Ecology 10 (2017), 355–374, Theorem 1, Eqs. (2)–(4), (10)–(24),
https://doi.org/10.1007/s12080-017-0335-2. -/
theorem_wanted lifetime_reproductive_output_R0
    (τ α : ℕ) (hτ : 0 < τ) (hα : 0 < α)
    (U : Matrix (Fin τ) (Fin τ) ℝ) (M : Matrix (Fin α) (Fin τ) ℝ)
    (hP : Matrix.fromBlocks U 0 M 1 ∈ Matrix.colStochastic ℝ (Fin τ ⊕ Fin α))
    (hU : spectralRadius ℂ (U.map Complex.ofReal) < 1)
    (q : Matrix (Fin τ ⊕ Fin α) (Fin τ ⊕ Fin α) (Measure ℝ))
    (μ : Fin τ → Measure (RewardPath τ α))
    (hprocess : IsRewardProcess (Matrix.fromBlocks U 0 M 1) q μ) :
    let R := rewardMoments q
    let N := (1 - U)⁻¹
    let ρ := lifetimeMoments μ
    ∀ (newborn : Fin τ) (f : Fin τ → ℝ) (F : Matrix (Fin τ) (Fin τ) ℝ),
      (∀ j, 0 ≤ f j) → F = Matrix.vecMulVec (Pi.single newborn 1) f →
      R 1 = (fun _ s => Sum.elim f (fun _ => 0) s) →
      ρ 1 = N.transpose.mulVec f ∧
      ρ 1 newborn = dotProduct f (N.mulVec (Pi.single newborn 1)) ∧
      ρ 1 newborn = MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0 F (1 - U)

end WantedExt.Biology.LifetimeReproductiveOutputWanted
