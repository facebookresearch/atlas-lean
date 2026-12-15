/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.ImpedanceCuring
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.HittingTime

/-!
# Curing an SIS epidemic along a crusade, and fair crusades

Two parts of the impedance-based curing theorem. The first is the curing policy: under a budget
exceeding the cutwidth by a polylogarithmic factor, a policy within that budget drives the
epidemic to extinction in expected time `O(n log² n / r)`. The second is fairness: the
polylogarithmic approximation of the impedance survives demographic checkpoints, exactly for one
checkpoint and with a doubling of the fairness factor for a doubling sequence of checkpoints.

The approximation of the impedance itself, the theorem's remaining part, is
`MathlibExt.Combinatorics.Graph.Impedance.width_order_le_log_sq`, and the vocabulary of
networks, cuts, crusades, impedance and fair impedance is
`Domains.Biology.Epidemiology.ImpedanceCuring` and
`MathlibExt.Combinatorics.Graph.Impedance`.

The controlled process is the continuous-time Markov chain on the infected sets whose rate
matrix `curingRateMatrix` this module defines: a susceptible node is infected at the rate of its
infected neighbours, and an infected node is cured at the rate the policy gives it in the
current state. Its expected extinction time is the mean hitting time of the empty set,
`ProbabilityTheory.ctmcHittingTime` integrated against `ctmcInputMeasure`.

As the source's proof of its Theorem 1 does, the policy is read as a function of the current
infected set: the crusade is fixed in advance, and both the curing of its next node and the
waiting period, during which nothing is cured, depend on the current set alone.

## References

* Yuhao Yi, Liren Shan, Shijie Wang, Philip E. Paré and Karl H. Johansson, *Dynamic Curing and
  Network Design in SIS Epidemic Processes*, arXiv:2211.06028: §2.2 for the process and the
  budget, Theorem 1 for the curing policy and its expected extinction time, and Theorems 3 and 4
  for the fair approximation.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ImpedanceCuringWanted

open Finset MeasureTheory ProbabilityTheory
open MathlibExt.Combinatorics.Graph.Impedance
open Domains.Biology.Epidemiology.ImpedanceCuring

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The jump rate of the controlled SIS process.** For a contact network `N` and a policy `ρ`
giving, in each infected set, a curing rate to each node, the rate of the transition from the
infected set `S` to the infected set `T` is `N.infectionRate S v` when `T = insert v S` for a
susceptible `v`, and `ρ S v` when `T = S.erase v` for an infected `v`.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028, §2.2: a susceptible node `v`
becomes infected at rate `∑_{u ∈ I(t)} w u v` and an infected node `u` is cured at rate
`ρ_u(t)`. Reading the rates as a jump rate between infected sets is derived here. -/
noncomputable def curingJumpRate (N : ContactNetwork V) (ρ : Finset V → V → ℝ)
    (S T : Finset V) : ℝ :=
  ∑ v, ((if v ∉ S ∧ T = insert v S then N.infectionRate S v else 0) +
    (if v ∈ S ∧ T = S.erase v then ρ S v else 0))

/-- **The rate matrix of the controlled SIS process** on the infected sets: off the diagonal the
jump rates `curingJumpRate`, and on the diagonal minus the total rate out of the state.

Source: derived here, for the process of Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028,
§2.2. -/
noncomputable def curingRateMatrix (N : ContactNetwork V) (ρ : Finset V → V → ℝ) :
    Matrix (Finset V) (Finset V) ℝ :=
  Matrix.of fun S T =>
    if T = S then -∑ T' ∈ univ.erase S, curingJumpRate N ρ S T' else curingJumpRate N ρ S T

/-- **A curing policy within the budget `r`**: in every infected set the curing rates are a
curing allocation of `r`, that is, nonnegative and of total at most `r`.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028, §2.2, the budget
`∑_u ρ_u(t) ≤ r`. Making the allocation a function of the current infected set is derived here;
the source's policy fixes a crusade in advance and depends on the current set alone. -/
def IsPolicy (r : ℝ) (ρ : Finset V → V → ℝ) : Prop :=
  ∀ S : Finset V, ContactNetwork.IsCuringAllocation r (ρ S)

/-- **Curing along a crusade with a polylogarithmic budget.** Let `N` be a contact network on
`n` nodes whose cutwidth is `𝒲`, and let the curing budget satisfy
`r ≥ α 𝒲 (log n)²` and `r ≥ 8 d_max log n` for the absolute constant `α` of the theorem. Then
there are a policy within the budget and a constant `C` with: from every initial infected set,
the expected time until the controlled process reaches the empty set is at most
`C n (log n)² / r`.

The policy is the source's: cure along a crusade whose width approximates the impedance, waiting
while the cut of the infected set is too large for the budget. This statement asks only for the
existence of a policy with the bound, as the Lean statement of the theorem's first part,
`width_order_le_log_sq`, asks only for the width of the constructed order; the source's claim
that the policy is computable in polynomial time is not part of it, there being no model here of
the running time of a policy.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028, Theorem 1: "Given a graph `G`,
suppose the curing budget `r ≥ max{α𝒲 log² n, 8 d_max log n}`, where `𝒲` is the cutwidth of
graph `G` and `α` is a fixed constant. Then, there exists a polynomial-time curing algorithm
such that the expected extinction time is at most `O(n log² n/r)`." -/
theorem_wanted exists_policy_lintegral_extinctionTime_le [Nonempty V] :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ (N : ContactNetwork V) (r : ℝ), 0 < r →
      α * cutwidth N.w * Real.log (Fintype.card V) ^ 2 ≤ r →
      8 * N.maxDegree * Real.log (Fintype.card V) ≤ r →
      ∃ ρ : Finset V → V → ℝ, IsPolicy r ρ ∧
        ∃ hQ : IsRateMatrix (curingRateMatrix N ρ), ∀ S₀ : Finset V,
          ∫⁻ ω, ctmcHittingTime (curingRateMatrix N ρ) S₀ {∅} ω ∂ctmcInputMeasure hQ ≤
            ENNReal.ofReal (C * Fintype.card V * Real.log (Fintype.card V) ^ 2 / r)

/-- **A fair crusade at one checkpoint.** With demographic groups given by `g` and a single
checkpoint `τ`, a bag `A` of `k` nodes whose `γ`-fair impedance is the real number `δ` has a
`γ`-fair crusade to the empty bag whose width is at most `C (log k)² δ`, for an absolute
constant `C`.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028, Theorem 3: "Given a bag `A` with
size `k`, we have a `O(log² k)`-approximation algorithm for `γ`-fair impedance of a bag `A` in a
graph `G` with respect to groups `V₁, …, V_ℓ` and one checkpoint `T = {τ₁}`." The algorithm's
running time is not part of this statement, as for the theorem's first part. -/
theorem_wanted exists_isFairCrusade_width_le_log_sq {ι : Type*} [DecidableEq ι] :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ContactNetwork V) (g : V → ι) (γ : ℝ) (τ : ℕ) (A : Finset V) (δ : ℝ),
      1 ≤ γ → fairImpedance N g γ [τ] A = (δ : WithTop ℝ) →
        ∃ l ∈ fairOrderings g γ [τ] A,
          width N.w (crusadeOf l) ≤ C * Real.log A.card ^ 2 * δ

/-- **A fair crusade at doubling checkpoints.** With demographic groups given by `g` and
checkpoints `τ₁ < ⋯ < τ_s` in which each gap is at least the previous checkpoint,
`τ_i - τ_{i-1} ≥ τ_{i-1}`, a bag `A` of `k` nodes whose `γ`-fair impedance is the real number
`δ` has a `2γ`-fair crusade to the empty bag whose width is at most `C (log k)² δ`: a bicriteria
guarantee, the fairness factor doubling while the width keeps the `O(log² k)` approximation.

Source: Yi, Shan, Wang, Paré and Johansson, arXiv:2211.06028, Theorem 4: "Given a bag `A` with
size `k`, suppose the set of checkpoints `T = {τ₁, τ₂, …, τ_s}` satisfy that
`τ_i − τ_{i−1} ≥ τ_{i−1}` for every `i = 2, 3, …, s`. We have an algorithm that finds a
`2γ`-fair crusade of bag `A` that satisfies: the width of this crusade is at most `O(log² k)`
times the `γ`-fair impedance of a bag `A`." The algorithm's running time is not part of this
statement, as for the theorem's first part. -/
theorem_wanted exists_isFairCrusade_two_mul_width_le_log_sq {ι : Type*} [DecidableEq ι] :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ContactNetwork V) (g : V → ι) (γ : ℝ) (τ : List ℕ) (A : Finset V)
      (δ : ℝ), 1 ≤ γ → (0 :: τ).IsChain (· < ·) →
      (∀ ab ∈ τ.zip (τ.drop 1), ab.1 ≤ ab.2 - ab.1) →
      fairImpedance N g γ τ A = (δ : WithTop ℝ) →
        ∃ l ∈ fairOrderings g (2 * γ) τ A,
          width N.w (crusadeOf l) ≤ C * Real.log A.card ^ 2 * δ

end WantedExt.Biology.Epidemiology.ImpedanceCuringWanted
