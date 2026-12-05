/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.EmpiricalDeviationsLimits
import Mathlib.Analysis.SpecificLimits.Basic

open Finset Filter Topology
open MathlibExt.GameTheory.EmpiricalDeviations
open MathlibExt.GameTheory.NoRegretDynamics
open MathlibExt.GameTheory.CorrelatedEquilibrium

namespace MathlibExtTest.EmpiricalDeviationsLimits

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, Fintype (S i)]
  [∀ i, DecidableEq (S i)] {cost : ι → (∀ i, S i) → ℝ}

/-- Errors `1 / (n + 1)`: a convergent subsequence exists, and its limit is a correlated
equilibrium. -/
example {ψ : ℕ → (∀ i, S i) → ℝ} (h : ∀ n, IsCorrelatedEq cost (ψ n) (1 / ((n : ℝ) + 1))) :
    ∃ (ψ₀ : (∀ i, S i) → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (ψ ∘ φ) atTop (𝓝 ψ₀) ∧
      IsCorrelatedEq cost ψ₀ 0 :=
  exists_subseq_tendsto_isCorrelatedEq h tendsto_one_div_add_atTop_nhds_zero_nat

/-- The same for coarse correlated equilibria. -/
example {ψ : ℕ → (∀ i, S i) → ℝ}
    (h : ∀ n, IsCoarseCorrelatedEq cost (ψ n) (1 / ((n : ℝ) + 1))) :
    ∃ (ψ₀ : (∀ i, S i) → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (ψ ∘ φ) atTop (𝓝 ψ₀) ∧
      IsCoarseCorrelatedEq cost ψ₀ 0 :=
  exists_subseq_tendsto_isCoarseCorrelatedEq h tendsto_one_div_add_atTop_nhds_zero_nat

/-- Histories of lengths `n + 1` whose fixed-deviation regrets are at most `1`: some subsequence
of empirical distributions converges, to a CCE. -/
example {play : ∀ n : ℕ, Fin (n + 1) → ∀ i, S i}
    (hreg : ∀ n i a, regret cost (play n) i a ≤ ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1))) :
    ∃ (ψ₀ : (∀ i, S i) → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => empirical (play (φ n))) atTop (𝓝 ψ₀) ∧ IsCoarseCorrelatedEq cost ψ₀ 0 :=
  exists_subseq_empirical_tendsto_isCoarseCorrelatedEq tendsto_one_div_add_atTop_nhds_zero_nat
    hreg

/-- Histories whose conditional regrets are at most `1`: every subsequential limit of the
empirical distributions is a correlated equilibrium. -/
example {play : ∀ n : ℕ, Fin (n + 1) → ∀ i, S i}
    (hreg : ∀ n i (j k : S i), condRegret cost (play n) i j k ≤
      ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {ψ₀ : (∀ i, S i) → ℝ}
    (hlim : Tendsto (fun n => empirical (play (φ n))) atTop (𝓝 ψ₀)) :
    IsCorrelatedEq cost ψ₀ 0 :=
  isCorrelatedEq_of_subseq_empirical_tendsto tendsto_one_div_add_atTop_nhds_zero_nat hreg hφ hlim

/-- Along a filter, the hypothesis is needed only eventually, and the error may converge to a
nonzero limit: laws that are `(1 + 1/(n+1))`-correlated equilibria from some index on have
`1`-correlated equilibria as limits. -/
example {ψ : ℕ → (∀ i, S i) → ℝ} {ψ₀ : (∀ i, S i) → ℝ}
    (h : ∀ᶠ n in atTop, IsCorrelatedEq cost (ψ n) (1 + 1 / ((n : ℝ) + 1)))
    (hψ : Tendsto ψ atTop (𝓝 ψ₀)) : IsCorrelatedEq cost ψ₀ 1 := by
  have hε : Tendsto (fun n : ℕ => 1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)
  exact isCorrelatedEq_of_tendsto h hψ hε

/-- The limit of a sequence of distributions is a distribution. -/
example {ψ : ℕ → (∀ i, S i) → ℝ} {ψ₀ : (∀ i, S i) → ℝ} (h : ∀ n, IsDistribution (ψ n))
    (hψ : Tendsto ψ atTop (𝓝 ψ₀)) : IsDistribution ψ₀ :=
  isDistribution_of_tendsto (Eventually.of_forall h) hψ

/-! ### Limits are not unique

In a two-player coordination game, the point masses at the two diagonal profiles are exact
correlated equilibria. The sequence alternating between them has two subsequences converging to
these two different correlated equilibria. -/

/-- Each player pays `1` unless the two actions agree. -/
noncomputable def coordCost (_ : Fin 2) (s : Fin 2 → Fin 2) : ℝ := if s 0 = s 1 then 0 else 1

/-- The point mass at a profile. -/
noncomputable def pointMass (s₀ : Fin 2 → Fin 2) (s : Fin 2 → Fin 2) : ℝ := if s = s₀ then 1 else 0

theorem pointMass_diagonal_isCorrelatedEq (b : Fin 2) :
    IsCorrelatedEq coordCost (pointMass ![b, b]) 0 := by
  refine isCorrelatedEq_dirac fun i a => ?_
  unfold coordCost
  have : (![b, b] : Fin 2 → Fin 2) 0 = ![b, b] 1 := rfl
  simp only [this, ↓reduceIte]
  split_ifs <;> norm_num

/-- The sequence alternating between the two diagonal point masses. -/
noncomputable def alternating (n : ℕ) : (Fin 2 → Fin 2) → ℝ :=
  if Even n then pointMass ![0, 0] else pointMass ![1, 1]

/-- Two subsequences of exact correlated equilibria converge to two different correlated
equilibria. -/
example : ∃ (φ₁ φ₂ : ℕ → ℕ) (ψ₁ ψ₂ : (Fin 2 → Fin 2) → ℝ), StrictMono φ₁ ∧ StrictMono φ₂ ∧
    Tendsto (alternating ∘ φ₁) atTop (𝓝 ψ₁) ∧ Tendsto (alternating ∘ φ₂) atTop (𝓝 ψ₂) ∧
    IsCorrelatedEq coordCost ψ₁ 0 ∧ IsCorrelatedEq coordCost ψ₂ 0 ∧ ψ₁ ≠ ψ₂ := by
  have hce : ∀ n, IsCorrelatedEq coordCost (alternating n) ((fun _ : ℕ => (0 : ℝ)) n) :=
    fun n => by
      unfold alternating
      split_ifs
      · exact pointMass_diagonal_isCorrelatedEq 0
      · exact pointMass_diagonal_isCorrelatedEq 1
  have e1 : alternating ∘ (fun n => 2 * n) = fun _ => pointMass ![0, 0] := by
    funext n; simp [alternating]
  have e2 : alternating ∘ (fun n => 2 * n + 1) = fun _ => pointMass ![1, 1] := by
    funext n; simp [alternating, Nat.not_even_bit1]
  have m1 : StrictMono fun n : ℕ => 2 * n := fun a b h => by dsimp only; omega
  have m2 : StrictMono fun n : ℕ => 2 * n + 1 := fun a b h => by dsimp only; omega
  have t1 : Tendsto (alternating ∘ fun n => 2 * n) atTop (𝓝 (pointMass ![0, 0])) := by
    rw [e1]; exact tendsto_const_nhds
  have t2 : Tendsto (alternating ∘ fun n => 2 * n + 1) atTop (𝓝 (pointMass ![1, 1])) := by
    rw [e2]; exact tendsto_const_nhds
  refine ⟨_, _, _, _, m1, m2, t1, t2,
    isCorrelatedEq_of_subseq_tendsto hce tendsto_const_nhds m1 t1,
    isCorrelatedEq_of_subseq_tendsto hce tendsto_const_nhds m2 t2, fun h => ?_⟩
  have := congrFun h ![0, 0]
  simp [pointMass] at this

end MathlibExtTest.EmpiricalDeviationsLimits
