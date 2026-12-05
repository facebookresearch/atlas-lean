/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.Quasispecies
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Survival of the flattest: a middle plateau versus a sharp peak

Binary genotypes undergo independent per-site mutation. The equilibrium masses refer
respectively to the all-zero genotype and the entire middle Hamming class.
-/

@[expose] public section

namespace WantedExt.Biology.SurvivalOfFlattestWanted

open Filter Topology
open MathlibExt.Biology.Dynamics.Quasispecies
open scoped BigOperators

/-- Fitness `δ` at the all-zero genotype, `σ` on the middle Hamming class, and `1`
elsewhere. The landscape is used only at positive even lengths, so the two classes are disjoint. -/
noncomputable def sharpPeakPlateauFitness {ℓ : ℕ} (δ σ : ℝ) (u : Fin ℓ → Bool) : ℝ := by
  classical
  exact if u = (fun _ ↦ false) then δ
    else if hammingDist u (fun _ ↦ false) = ℓ / 2 then σ else 1

/-- Independent bit flips with per-site mutation probability `q ∈ [0, 1]`.
`hammingDist_le_card_fintype` bounds the Hamming distance by `ℓ`, so the natural-number
subtraction in the exponent counts unchanged sites. -/
noncomputable def mutationKernel {ℓ : ℕ} (q : ℝ) (u v : Fin ℓ → Bool) : ℝ :=
  q ^ hammingDist u v * (1 - q) ^ (ℓ - hammingDist u v)

/-- A nonnegative normalized equilibrium of the finite sharp-peak/plateau mutation-selection
matrix, with eigenvalue `λ` equal to its mean fitness. -/
def IsSharpPeakPlateauEquilibrium {ℓ : ℕ} (δ σ q mean : ℝ)
    (x : (Fin ℓ → Bool) → ℝ) : Prop :=
  (∀ u, 0 ≤ x u) ∧ (∑ u, x u) = 1 ∧
    mean = ∑ u, sharpPeakPlateauFitness δ σ u * x u ∧
    ∀ v, mean * x v = ∑ u, x u * sharpPeakPlateauFitness δ σ u * mutationKernel q u v

/-- Total mass of the middle Hamming class; the sum ranges over all binary genotypes. -/
noncomputable def plateauMass {ℓ : ℕ} (x : (Fin ℓ → Bool) → ℝ) : ℝ := by
  classical
  exact ∑ u, if hammingDist u (fun _ ↦ false) = ℓ / 2 then x u else 0

/-- The `k`th term of the inner plateau series at positive integer time `n`. -/
noncomputable def plateauSeriesTerm (a : ℝ) (n k : ℕ) : ℝ :=
  (a * n) ^ (2 * k) / ((2 : ℝ) ^ (2 * k) * (k.factorial : ℝ) ^ 2)

/-- A plateau eigenvalue greater than `1`, with convergent inner series and the outer series
summing to `1 / (σ - 1)`. The outer index `n + 1` starts at `1`; the inner index starts at `0`. -/
def IsPlateauEigenvalue (a σ Λ : ℝ) : Prop :=
  1 < Λ ∧ (∀ n : ℕ, Summable (plateauSeriesTerm a (n + 1))) ∧
    HasSum (fun n : ℕ ↦ Real.exp (-a * (n + 1)) / Λ ^ (n + 1) *
      ∑' k : ℕ, plateauSeriesTerm a (n + 1) k) (1 / (σ - 1))

/-- **Survival of the flattest.** For `a > 0`, `σ > 1`, and `δ ≥ 1`, there is a unique
plateau eigenvalue `Λ > 1` given by the convergent nested series. Along every sequence of
positive even lengths `ℓ → ∞` and mutation probabilities `q → 0` with `ℓ q → a`, the
mean fitness tends to `max (δ exp(-a)) Λ`. Under strict plateau dominance, the sharp-peak
mass tends to zero and the plateau mass to `(Λ - 1) / (σ - 1)`. Under strict sharp-peak
dominance, these limits are respectively `(δ exp(-a) - 1) / (δ - 1)` and zero.
No frequency limit is asserted at equality.

The sharp-peak limit uses `masterEquilibrium δ (Real.exp (-a))`; its error-threshold
interpretation is `masterEquilibrium_exp_pos_iff`. Here `q` is mutation probability,
whereas the imported single-peak approximation uses copying fidelity. The probability
bounds `0 < q < 1` follow the source and ensure a positive mutation matrix. Positive
lengths keep the sharp peak disjoint from the plateau; `δ = 1` is allowed.

Source: Maxime Berger and Raphaël Cerf, "Survival of the flattest in the quasispecies model",
Advances in Applied Probability 57 (2025), 566–606, https://doi.org/10.1017/apr.2024.39.
Numbering follows arXiv:2306.09221, Theorem 1.26 and Proposition 2.6,
https://doi.org/10.48550/arXiv.2306.09221. -/
theorem_wanted survival_of_flattest (a δ σ : ℝ) (ha : 0 < a) (hδ : 1 ≤ δ) (hσ : 1 < σ) :
    ∃ Λ : ℝ, IsPlateauEigenvalue a σ Λ ∧
      (∀ Λ' : ℝ, IsPlateauEigenvalue a σ Λ' → Λ' = Λ) ∧
      ∀ (ℓ : ℕ → ℕ) (q mean : ℕ → ℝ) (x : (j : ℕ) → (Fin (ℓ j) → Bool) → ℝ)
        (hℓ : ∀ j, 0 < ℓ j ∧ Even (ℓ j))
        (hq : ∀ j, 0 < q j ∧ q j < 1)
        (hℓlim : Tendsto ℓ atTop atTop) (hqlim : Tendsto q atTop (𝓝 0))
        (hscale : Tendsto (fun j ↦ (ℓ j : ℝ) * q j) atTop (𝓝 a))
        (heq : ∀ j, IsSharpPeakPlateauEquilibrium δ σ (q j) (mean j) (x j)),
        Tendsto mean atTop (𝓝 (max (δ * Real.exp (-a)) Λ)) ∧
        (δ * Real.exp (-a) < Λ →
          Tendsto (fun j ↦ x j (fun _ ↦ false)) atTop (𝓝 0) ∧
          Tendsto (fun j ↦ plateauMass (x j)) atTop (𝓝 ((Λ - 1) / (σ - 1)))) ∧
        (Λ < δ * Real.exp (-a) →
          Tendsto (fun j ↦ plateauMass (x j)) atTop (𝓝 0) ∧
          Tendsto (fun j ↦ x j (fun _ ↦ false)) atTop
            (𝓝 (masterEquilibrium δ (Real.exp (-a)))))

end WantedExt.Biology.SurvivalOfFlattestWanted
