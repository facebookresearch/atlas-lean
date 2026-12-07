/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.Normed.Lp.Matrix
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Matrix-norm containment along a discrete-time epidemic trajectory
-/

@[expose] public section

namespace WantedExt.Biology.MatrixNormContainmentWanted

open scoped BigOperators ENNReal Matrix
open WithLp (toLp)

/-- The matrix norm induced by the real finite-dimensional ℓq vector norm, including
`q = ∞`, obtained from the operator norm of matrix multiplication on `PiLp`. -/
noncomputable def inducedLpNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (A : Matrix ι ι ℝ) : ℝ :=
  ‖(Matrix.toLpLin q q A).toContinuousLinearMap‖

/-- **Matrix-norm condition for epidemic containment along a trajectory.** In the infected
subsystem of the discrete-time network SIQHDR model, suppose the transition matrices
`A(t) = 1 + Ψ(t)` have induced ℓq norm at most a constant `c < 1` for every `t ≥ t₀`.
Then both the reference infected trajectory and every signed infected-only perturbation
decay with bound `c^(t - t₀)` in the same vector norm.

Only the free-to-move compartments `S`, `I`, `R` enter these matrices. The nonnegative
populations and rates, commuting and distancing fractions in `[0,1]`, and daily removal
bound are the model assumptions used in Proposition 1. Positive present populations
`hN` specify the regime in which the source's population ratios are defined.
The explicit correction `Γ` is equation (8): its infected share is at most one, giving
the entrywise comparison `0 ≤ A + Γ ≤ A` needed for Lemma 1. No independent norm bound
on `A + Γ`, or sign restriction on the perturbation, is assumed.

Source: M. Coraggio, S. Xie, F. De Lellis, G. Russo and M. di Bernardo,
"Intermittent non-pharmaceutical strategies to mitigate the COVID-19 epidemic in a
network model of Italy via constrained optimization", arXiv:2103.16502 (2021),
Mathematical Preliminaries, Lemma 1; Section II, equations (1b), (2), (3);
Section III, equations (5)–(8) and Proposition 1,
https://doi.org/10.48550/arXiv.2103.16502.
Published in 2021 60th IEEE Conference on Decision and Control (CDC), 3538–3543,
https://doi.org/10.1109/cdc45484.2021.9683420. -/
public theorem_wanted containment_of_inducedLpNorm_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (q : ℝ≥0∞) [Fact (1 ≤ q)] (t₀ : ℕ) (c β γ : ℝ)
    (S I R δI : ℕ → ι → ℝ) (α : ℕ → ι → ℝ) (ψ : ι → ℝ)
    (ρ : ℕ → ι → ℝ) (φ : ℕ → Matrix ι ι ℝ)
    (hc : c < 1) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hψ : ∀ i, 0 ≤ ψ i)
    (hpop : ∀ t, t₀ ≤ t → ∀ i, 0 ≤ S t i ∧ 0 ≤ I t i ∧ 0 ≤ R t i)
    (hα : ∀ t, t₀ ≤ t → ∀ i, 0 ≤ α t i)
    (hremoval : ∀ t, t₀ ≤ t → ∀ i, γ + α t i + ψ i ≤ 1)
    (hρ : ∀ t, t₀ ≤ t → ∀ i, ρ t i ∈ Set.Icc (0 : ℝ) 1)
    (hφ : ∀ t, t₀ ≤ t → ∀ i j, φ t i j ∈ Set.Icc (0 : ℝ) 1) :
    let N : ℕ → ι → ℝ := fun t k =>
      ∑ r, φ t r k * (S t r + I t r + R t r)
    let Ψ : ℕ → Matrix ι ι ℝ := fun t i j =>
      β * S t i * (∑ k, ρ t k * φ t i k * φ t j k / N t k) -
        (α t i + ψ i + γ) * (if i = j then 1 else 0)
    let A : ℕ → Matrix ι ι ℝ := fun t => 1 + Ψ t
    let Γ : ℕ → Matrix ι ι ℝ := fun t i j =>
      -(β * S t i) * ∑ k,
        (ρ t k * φ t i k * φ t j k / N t k) *
          (∑ r, φ t r k * I t r / N t k)
    ∀ (hN : ∀ t, t₀ ≤ t → ∀ k, 0 < N t k)
      (hI : ∀ t, t₀ ≤ t → I (t + 1) = A t *ᵥ I t)
      (hδI : ∀ t, t₀ ≤ t → δI (t + 1) = (A t + Γ t) *ᵥ δI t)
      (hcontract : ∀ t, t₀ ≤ t → inducedLpNorm q (A t) ≤ c),
      ∀ t, t₀ ≤ t →
        ‖toLp q (I t)‖ ≤ c ^ (t - t₀) * ‖toLp q (I t₀)‖ ∧
        ‖toLp q (δI t)‖ ≤ c ^ (t - t₀) * ‖toLp q (δI t₀)‖

end WantedExt.Biology.MatrixNormContainmentWanted
