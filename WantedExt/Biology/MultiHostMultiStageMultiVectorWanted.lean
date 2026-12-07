/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.Data.Matrix.Diagonal

/-!
# Basic reproduction number of the multi-host, multi-stage, multi-vector model

Place: Biology/epidemiology/deterministic-transmission-models

The matrices below are the new-infection and transition Jacobians at the disease-free
equilibrium of Bichara's limiting model. Stages are indexed by `Fin n`: index `l` represents
the source's stage `l + 1`. The infected coordinates are latent hosts, infectious host stages,
and infectious vectors. Susceptible populations at this equilibrium equal the limiting totals.
-/

@[expose] public section

namespace WantedExt.Biology.MultiHostMultiStageMultiVectorWanted

open Matrix
open scoped BigOperators Matrix

/-- Parameters of the host `SEIⁿR` and vector `SI` model; `B l` is host-to-vector
infectiousness at stage `l`, whereas `Bdiamond` is vector-to-host infectiousness. -/
structure Params (H J : Type*) (n : ℕ) where
  Λh : H → ℝ
  μ : H → ℝ
  ν : H → ℝ
  η : Fin n → H → ℝ
  γ : Fin n → H → ℝ
  Λv : J → ℝ
  μv : J → ℝ
  δv : J → ℝ
  A : Matrix H J ℝ
  Bdiamond : Matrix H J ℝ
  B : Fin n → Matrix H J ℝ

/-- Biological rate conditions and positive population denominators. Zero transmission,
incubation, recovery, progression, and control rates are permitted. -/
structure Params.IsAdmissible {H J : Type*} {n : ℕ} (p : Params H J n) : Prop where
  hostRecruitment_pos : ∀ i, 0 < p.Λh i
  hostMortality_pos : ∀ i, 0 < p.μ i
  incubation_nonneg : ∀ i, 0 ≤ p.ν i
  recovery_nonneg : ∀ l i, 0 ≤ p.η l i
  progression_nonneg : ∀ l i, 0 ≤ p.γ l i
  terminalProgression_zero : ∀ l i, l.val + 1 = n → p.γ l i = 0
  vectorRecruitment_pos : ∀ j, 0 < p.Λv j
  vectorMortality_nonneg : ∀ j, 0 ≤ p.μv j
  control_nonneg : ∀ j, 0 ≤ p.δv j
  vectorExit_pos : ∀ j, 0 < p.μv j + p.δv j
  biting_nonneg : ∀ i j, 0 ≤ p.A i j
  vectorToHost_nonneg : ∀ i j, 0 ≤ p.Bdiamond i j
  hostToVector_nonneg : ∀ l i j, 0 ≤ p.B l i j

/-- Limiting host populations `N_h = Λ_h / μ`. -/
noncomputable def hostPopulation {H J : Type*} {n : ℕ} (p : Params H J n) : H → ℝ :=
  fun i => p.Λh i / p.μ i

/-- Limiting vector populations `N_v = Λ_v / (μ_v + δ_v)`. -/
noncomputable def vectorPopulation {H J : Type*} {n : ℕ} (p : Params H J n) : J → ℝ :=
  fun j => p.Λv j / (p.μv j + p.δv j)

/-- Total exit rate `α_l = μ + η_l + γ_l` from an infectious host stage. -/
noncomputable def stageExit {H J : Type*} {n : ℕ} (p : Params H J n)
    (l : Fin n) (i : H) : ℝ :=
  p.μ i + p.η l i + p.γ l i

/-- Probability of reaching stage `l`, multiplied by its mean duration. The product over
earlier stages is empty, and hence equals one, at the first stage. -/
noncomputable def stageWeight {H J : Type*} {n : ℕ} (p : Params H J n)
    (l : Fin n) (i : H) : ℝ :=
  (p.ν i / (p.μ i + p.ν i)) *
    (∏ k ∈ Finset.univ.filter (fun k : Fin n => k < l), p.γ k i / stageExit p k i) /
    stageExit p l i

/-- Infected coordinates `(E, I₁, …, Iₙ, I_v)`. -/
abbrev Infected (H J : Type*) (n : ℕ) := (H ⊕ (Fin n × H)) ⊕ J

/-- New-infection Jacobian at `S = N_h`, `S_v = N_v`: vectors infect latent hosts,
and infectious host stages infect vectors. -/
noncomputable def newInfectionMatrix {H J : Type*} {n : ℕ} (p : Params H J n) :
    Matrix (Infected H J n) (Infected H J n) ℝ :=
  fun row col => match row, col with
    | .inl (.inl i), .inr j => (p.A ⊙ p.Bdiamond) i j
    | .inr j, .inl (.inr (l, i)) =>
        vectorPopulation p j * (p.A ⊙ p.B l) i j / hostPopulation p i
    | _, _ => 0

/-- Transition Jacobian in the subtraction convention `F - V`: exits have positive
diagonal entries and progression has negative entries. This is the negative of the
transition matrix displayed in Bichara's proof of Lemma 2.1. -/
noncomputable def transitionMatrix {H J : Type*} [DecidableEq H] [DecidableEq J]
    {n : ℕ} (p : Params H J n) : Matrix (Infected H J n) (Infected H J n) ℝ :=
  fun row col => match row, col with
    | .inl (.inl i), .inl (.inl k) => if i = k then p.μ i + p.ν i else 0
    | .inl (.inr (l, i)), .inl (.inl k) =>
        if l.val = 0 ∧ i = k then -p.ν i else 0
    | .inl (.inr (l, i)), .inl (.inr (s, k)) =>
        if i = k then
          if l = s then stageExit p l i
          else if l.val = s.val + 1 then -p.γ s i else 0
        else 0
    | .inr j, .inr k => if j = k then p.μv j + p.δv j else 0
    | _, _ => 0

/-- The `p × p` vector-to-vector cycle matrix in Lemma 2.1, where `p` is the number
of vector species. Its stage weights combine progression probabilities and stage durations. -/
noncomputable def vectorCycleMatrix {H J : Type*} [Fintype H] [DecidableEq H]
    [Fintype J] [DecidableEq J] {n : ℕ} (p : Params H J n) : Matrix J J ℝ :=
  diagonal (vectorPopulation p) *
    (∑ l : Fin n, (p.A ⊙ p.B l)ᵀ * diagonal (stageWeight p l)) *
    diagonal (fun i => (hostPopulation p i)⁻¹) * (p.A ⊙ p.Bdiamond) *
    diagonal (fun j => (p.μv j + p.δv j)⁻¹)

/-- **Bichara's Lemma 2.1.** For finitely many nonempty host and vector species and
at least one infectious host stage, the square of the next-generation basic reproduction
number equals the spectral radius of `vectorCycleMatrix p`.

The limiting totals are `Λ_h / μ` and `Λ_v / (μ_v + δ_v)`. The stage-`l` weight is
`ν / (μ + ν) * (∏ k < l, γ_k / α_k) / α_l`, equivalently the source's ratio of the
products `ν * ∏ k < l, γ_k` and `(μ + ν) * ∏ k ≤ l, α_k`. Here `α_k = μ + η_k + γ_k`,
and progression out of the terminal stage vanishes. `IsAdmissible` makes explicit the
nonnegative biological rates and strictly positive population and exit denominators implicit
in the limiting model; no irreducibility is required. The right-hand matrix is complexified
and its spectral radius converted to `ℝ`, matching the existing definition of `R0`.

Sources: Derdei Bichara, *Global Analysis of Multi-Host and Multi-Vector Epidemic Models*,
arXiv:1807.02918 (2018), Section 1 (model), Section 2, Lemma 2.1,
https://doi.org/10.48550/arXiv.1807.02918; published in Journal of Mathematical Analysis and
Applications 475 (2019), 1532–1553, https://doi.org/10.1016/j.jmaa.2019.03.030. -/
theorem_wanted R0_sq_eq_spectralRadius
    {H J : Type*} [Fintype H] [DecidableEq H] [Nonempty H]
    [Fintype J] [DecidableEq J] [Nonempty J]
    {n : ℕ} (hn : 0 < n) (p : Params H J n) (hp : p.IsAdmissible) :
    (MathlibExt.Biology.Epidemiology.NextGenerationMatrix.R0
      (newInfectionMatrix p) (transitionMatrix p)) ^ 2 =
      (spectralRadius ℂ ((vectorCycleMatrix p).map (algebraMap ℝ ℂ))).toReal

end WantedExt.Biology.MultiHostMultiStageMultiVectorWanted
