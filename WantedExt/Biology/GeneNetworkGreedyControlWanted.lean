/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.MarkovMixing
public import MathlibExt.Probability.FiniteMarkovChainConvergence
public import Domains.Biology.Dynamics.GeneNetworkRankOne
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace WantedExt.Biology.GeneNetworkGreedyControlWanted

open Matrix
open WantedExt.Biology.GeneNetworkRankOneWanted

/-- Undesirable stationary mass `π_U`: the total stationary mass `∑ x ∈ U, π x`
on the undesirable states `U`. -/
noncomputable def undesirableMass {n : ℕ} (U : Finset (Fin n → Bool))
    (π : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ x ∈ U, π x

/-- Flip of the control gene `g` in Boolean state `x`: `x` with coordinate `g` negated. -/
def flipGene {n : ℕ} (g : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x g (!(x g))

/-- One-row perturbation at state `x`: row `x` of `P` replaced by the row of the `g`-flipped
state `x̃ = flipGene g x` taken from the source matrix `Q`, as the rank-one update
`P + (Pi.single x 1) bᵀ` with `b y = Q x̃ y - P x y`. In `undesirableMass_cssdMono`, `Q` is the
original (uncontrolled) matrix `P 0`. -/
def flipRow {n : ℕ} (P Q : Matrix (Fin n → Bool) (Fin n → Bool) ℝ)
    (g : Fin n) (x : Fin n → Bool) : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  P + vecMulVec (Pi.single x 1 : (Fin n → Bool) → ℝ)
    (fun y => Q (flipGene g x) y - P x y)

/-- Perturbation vector `b` for flipping gene `g` at state `y`: the row of the `g`-flipped
state in `Q` minus row `y` of `P`. With `a = Pi.single y 1`, `flipRow P Q g y` is the
rank-one update `P + vecMulVec a b`. -/
def flipPerturb {n : ℕ} (P Q : Matrix (Fin n → Bool) (Fin n → Bool) ℝ)
    (g : Fin n) (y : Fin n → Bool) : (Fin n → Bool) → ℝ :=
  fun z => Q (flipGene g y) z - P y z

/-- Rank-one update of the stationary distribution from the current `π` and fundamental
matrix `Z`, as in `stationaryDistribution_rankOne`: `π + ((π ⬝ᵥ a) / d) • (b ᵥ* Z)` with
`d = 1 - b ⬝ᵥ (Z *ᵥ a)`. -/
noncomputable def rankOnePiUpdate {n : ℕ} (π : (Fin n → Bool) → ℝ)
    (Z : Matrix (Fin n → Bool) (Fin n → Bool) ℝ)
    (a b : (Fin n → Bool) → ℝ) : (Fin n → Bool) → ℝ :=
  let d := 1 - b ⬝ᵥ (Z *ᵥ a)
  π + ((π ⬝ᵥ a) / d) • (b ᵥ* Z)

/-- Rank-one update of the fundamental matrix from the current `π` and `Z`, as in
`stationaryDistribution_rankOne`. -/
noncomputable def rankOneZUpdate {n : ℕ} (π : (Fin n → Bool) → ℝ)
    (Z : Matrix (Fin n → Bool) (Fin n → Bool) ℝ)
    (a b : (Fin n → Bool) → ℝ) : Matrix (Fin n → Bool) (Fin n → Bool) ℝ :=
  let d := 1 - b ⬝ᵥ (Z *ᵥ a)
  (1 - ((π ⬝ᵥ a) / d) • vecMulVec (fun _ => 1) (b ᵥ* Z)) *
    (Z + (1 / d) • vecMulVec (Z *ᵥ a) (b ᵥ* Z))

/-- **Conservative SSD control never increases undesirable stationary mass.**
For a gene network chain on Boolean states `Fin n → Bool` with control gene `g` and
undesirable states `U`, consider a conservative steady-state-distribution (CSSD) run of `K`
iterations producing `P 0, …, P K`: at each step, each undecided state's one-row
perturbation (its row replaced by its `g`-flipped row from the original uncontrolled
matrix `P 0`) has its undesirable mass computed from the current stationary distribution
`π` and fundamental matrix `Z` by the rank-one update formulas of
`stationaryDistribution_rankOne`; the perturbation with the largest decrease is chosen,
and it is applied only if its computed mass is strictly smaller, with `π` and `Z` updated
exactly by the same formulas. A state is undecided at iteration `k` when neither it nor
its `g`-flipped partner was chosen at an earlier iteration, since each accepted step
decides both the chosen state (control on) and its flipped partner (control off) and
removes both from the undecided set. Only `π 0` is assumed to be the stationary probability
vector of `P 0`, with `Z 0` its fundamental matrix; every later `π k` and `Z k` is the computed
update. Then, for `k₁ ≤ k₂ ≤ K`, every stationary vector `ρ₂` of `P k₂` with `∑ ρ₂ = 1` has
undesirable mass at most that of every stationary vector `ρ₁` of `P k₁` with `∑ ρ₁ = 1`.
Each chain is assumed irreducible and row-stochastic, as in the rank-one update formulas, as
is every candidate one-row perturbation; aperiodicity is not assumed.

Context: of its MFPT, BOA and SSD control policies, the source says that "there is no
theoretical guarantee that applying these control policies will lead to the reduction of
the stationary mass for undesirable states".

Source: X. Qian, I. Ivanov, N. Ghaffari and E. R. Dougherty, "Intervention in gene
regulatory networks via greedy control policies based on long-run behavior", BMC Systems
Biology 3 (2009), 61, Theorem 4, https://doi.org/10.1186/1752-0509-3-61. -/
public theorem_wanted undesirableMass_cssdMono
    {n : ℕ} (g : Fin n) (U : Finset (Fin n → Bool))
    (K : ℕ)
    (P : ℕ → Matrix (Fin n → Bool) (Fin n → Bool) ℝ)
    (x : ℕ → (Fin n → Bool))
    (π : ℕ → ((Fin n → Bool) → ℝ))
    (Z : ℕ → Matrix (Fin n → Bool) (Fin n → Bool) ℝ)
    (πcand : ℕ → (Fin n → Bool) → ((Fin n → Bool) → ℝ))
    (hP : ∀ k ≤ K, P k ∈ rowStochastic ℝ _)
    (hirr : ∀ k ≤ K, (P k).IsIrreducible)
    (hπ0 : ∀ y, 0 ≤ π 0 y)
    (hπ1 : ∑ y, π 0 y = 1)
    (hπstat : (π 0) ᵥ* P 0 = π 0)
    (hZ0 : Z 0 = fundamentalMatrix (P 0) (π 0))
    (hstep : ∀ k < K, P (k + 1) = flipRow (P k) (P 0) g (x k))
    (hundec : ∀ k < K, ∀ j < k, x j ≠ x k ∧ flipGene g (x j) ≠ x k)
    (hcand : ∀ k < K, ∀ y, (∀ j < k, x j ≠ y ∧ flipGene g (x j) ≠ y) →
      flipRow (P k) (P 0) g y ∈ rowStochastic ℝ _ ∧ (flipRow (P k) (P 0) g y).IsIrreducible)
    (hπupdate : ∀ k < K, π (k + 1) =
      rankOnePiUpdate (π k) (Z k) (Pi.single (x k) 1 : (Fin n → Bool) → ℝ)
        (flipPerturb (P k) (P 0) g (x k)))
    (hZupdate : ∀ k < K, Z (k + 1) =
      rankOneZUpdate (π k) (Z k) (Pi.single (x k) 1 : (Fin n → Bool) → ℝ)
        (flipPerturb (P k) (P 0) g (x k)))
    (hπcand : ∀ k < K, ∀ y, (∀ j < k, x j ≠ y ∧ flipGene g (x j) ≠ y) → πcand k y =
      rankOnePiUpdate (π k) (Z k) (Pi.single y 1 : (Fin n → Bool) → ℝ)
        (flipPerturb (P k) (P 0) g y))
    (hgreedy : ∀ k < K, ∀ y, (∀ j < k, x j ≠ y ∧ flipGene g (x j) ≠ y) →
      undesirableMass U (πcand k (x k)) ≤ undesirableMass U (πcand k y))
    (haccept : ∀ k < K,
      undesirableMass U (πcand k (x k)) < undesirableMass U (π k)) :
    ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → k₂ ≤ K → ∀ ρ₁ ρ₂ : (Fin n → Bool) → ℝ,
      (∑ y, ρ₁ y = 1) → ρ₁ ᵥ* P k₁ = ρ₁ → (∑ y, ρ₂ y = 1) → ρ₂ ᵥ* P k₂ = ρ₂ →
      undesirableMass U ρ₂ ≤ undesirableMass U ρ₁

end WantedExt.Biology.GeneNetworkGreedyControlWanted
