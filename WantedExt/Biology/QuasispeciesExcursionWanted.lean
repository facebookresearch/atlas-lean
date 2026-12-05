/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Excursion representation of the quasispecies eigenvector

The quasispecies distribution as the expected fitness-weighted occupation of each
genotype during one excursion of the mutation chain, after Cerf–Dalmau.
-/

@[expose] public section

namespace WantedExt.Biology.QuasispeciesExcursionWanted

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

/-- Mean fitness of a frequency vector `x` under the fitness function `f`:
`∑ v, x v * f v`. For the quasispecies solution this equals the Perron
eigenvalue `λ` of the `fM` matrix (see `quasispecies_excursion`). -/
def meanFitness (E : Type*) [Fintype E] (f x : E → ℝ) : ℝ :=
  ∑ v, x v * f v

/-- Stationary solutions of Eigen's quasispecies system: probability vectors `x`
with `x u * ∑ v, x v * f v = ∑ v, x v * f v * M v u` for every genotype `u`. -/
def IsQuasispeciesStationary (E : Type*) [Fintype E] (f : E → ℝ) (M : Matrix E E ℝ)
    (x : E → ℝ) : Prop :=
  (∀ u, 0 ≤ x u) ∧ ∑ u, x u = 1 ∧
    ∀ u, x u * ∑ v, x v * f v = ∑ v, x v * f v * M v u

/-- The law of the mutation chain with transition matrix `M` started at `w`.
`S i` is measurable for every `i`, and for every length `n` and path
`p : Fin (n + 1) → E` the finite-dimensional probability is the product of the
transition probabilities along `p` when `p` starts at `w`, and zero otherwise;
for `n = 0` this says `S 0 = w` almost surely. -/
def IsChainWithTransition (E : Type*) [DecidableEq E] [MeasurableSpace E]
    (M : Matrix E E ℝ) (Ω : Type*) [MeasurableSpace Ω] (S : ℕ → Ω → E)
    (μ : Measure Ω) (w : E) : Prop :=
  (∀ i, Measurable (S i)) ∧
    ∀ (n : ℕ) (p : Fin (n + 1) → E),
      μ (⋂ i : Fin (n + 1), S ↑i ⁻¹' {p i}) =
        (if p 0 = w then (1 : ENNReal) else 0) *
          ∏ i : Fin n, ENNReal.ofReal (M (p i.castSucc) (p i.succ))

/-- First return time `τ_w = inf {n ≥ 1 : S n ω = w}` of the chain to `w`,
the least such `n`, or `0` when the chain never returns. -/
noncomputable def returnTime (E : Type*) (Ω : Type*) (S : ℕ → Ω → E) (w : E)
    (ω : Ω) : ℕ := by
  classical
  exact if h : ∃ n : ℕ, 1 ≤ n ∧ S n ω = w then Nat.find h else 0

/-- Fitness weight `λ⁻ⁿ ∏_{k<n} f (S k ω)` of the `n`-th generation of an
excursion: each generation multiplies the weight by the fitness of the current
genotype and divides by the mean fitness `λ`. -/
noncomputable def excursionWeight (E : Type*) (f : E → ℝ) (Ω : Type*)
    (S : ℕ → Ω → E) (lam : ℝ) (ω : Ω) (n : ℕ) : ℝ :=
  (lam ^ n)⁻¹ * ∏ k ∈ Finset.range n, f (S k ω)

/-- Numerator of the excursion formula at `u`: the sum over the excursion from
`w` of the occupation indicator of `u` times the fitness weight. -/
noncomputable def excursionNumerator (E : Type*) [DecidableEq E] (f : E → ℝ)
    (Ω : Type*) (S : ℕ → Ω → E) (w u : E) (lam : ℝ) (ω : Ω) : ℝ :=
  ∑ n ∈ Finset.range (returnTime E Ω S w ω),
    (if S n ω = u then (1 : ℝ) else 0) * excursionWeight E f Ω S lam ω n

/-- Denominator of the excursion formula: the sum over the excursion from `w`
of the fitness weight. -/
noncomputable def excursionDenominator (E : Type*) (f : E → ℝ) (Ω : Type*)
    (S : ℕ → Ω → E) (w : E) (lam : ℝ) (ω : Ω) : ℝ :=
  ∑ n ∈ Finset.range (returnTime E Ω S w ω), excursionWeight E f Ω S lam ω n

/-- **Excursion representation of the quasispecies eigenvector.** Let `E` be a
finite nonempty genotype space, `f : E → ℝ` a fitness function with `0 < f u`
for all `u`, and `M` a stochastic mutation matrix with all entries positive
(hypothesis (H)). Then there exists a unique stationary probability vector `x`
of the quasispecies system — the normalized left Perron eigenvector of
`fM = (f u * M u v)` — whose mean fitness is the Perron eigenvalue `λ`; and
for the mutation chain `(Sₙ)` with transition matrix `M`, started at any
`w ∈ E` with first return time `τ_w`, that solution is the expected
fitness-weighted occupation of each genotype during one excursion from `w`:
`x u` is the ratio of the `E_w`-expectations of the weighted occupation sum
at `u` and of the total weight, with `λ` the mean fitness of `x`.
Taking `w = u`, the numerator is `1`, giving
`x w = 1 / E_w (∑_{n < τ_w} λ⁻ⁿ ∏_{k<n} f (S_k))`.
Nonemptiness of `E` (needed for the existence conclusion) and stochasticity of
`M` (the source's standing mutation-matrix condition, needed for `M` to be a
transition matrix) are supplied alongside the page's hypotheses.

Source: Raphaël Cerf and Joseba Dalmau, "The quasispecies distribution",
arXiv (2016), Sections 2–3 (quasispecies model, Perron–Frobenius) and
Section 12 (the Perron–Frobenius eigenvector: theorem and corollary),
https://doi.org/10.48550/arXiv.1609.05738. Published version: R. Cerf and
J. Dalmau, "The Quasispecies Equation and Classical Population Models",
Springer (2022), https://doi.org/10.1007/978-3-031-08663-2. -/
public theorem_wanted quasispecies_excursion
    (E : Type*) [Fintype E] [Nonempty E] [DecidableEq E] [MeasurableSpace E]
    [DiscreteMeasurableSpace E]
    (f : E → ℝ) (M : Matrix E E ℝ)
    (hf : ∀ u, 0 < f u)
    (hM : ∀ u v, 0 < M u v)
    (hMstoch : ∀ u, ∑ v, M u v = 1)
    (Ω : Type*) [MeasurableSpace Ω]
    (S : ℕ → Ω → E) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (w : E)
    (hchain : IsChainWithTransition E M Ω S μ w) :
    (∃! x, IsQuasispeciesStationary E f M x) ∧
      ∀ x, IsQuasispeciesStationary E f M x →
        (∀ u, x u = (∫ ω, excursionNumerator E f Ω S w u (meanFitness E f x) ω ∂μ) /
            (∫ ω, excursionDenominator E f Ω S w (meanFitness E f x) ω ∂μ)) ∧
          x w = 1 / (∫ ω, excursionDenominator E f Ω S w (meanFitness E f x) ω ∂μ)

end WantedExt.Biology.QuasispeciesExcursionWanted
