/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Stochastic Lotka–Volterra food chains with intraspecific competition

The model of Hening and Nguyen: `n ≥ 2` species, the prey `X₁` and predators `X₂, …, Xₙ`,
each eating the one below, with positive interaction coefficients and the noise factor `Γ`.
This module defines the model data and its derived quantities: the noise covariance and the
noise-corrected rates, the per-capita drift, the tridiagonal systems (1.3) with their
solutions and the invasion rates, the forward-sweep coefficients (3.2), and, for a family of
paths, the transition probabilities and the time averages. Indices are `0`-based: species `i`
here is species `i + 1` of the source.

Source: A. Hening and D. H. Nguyen, "Persistence in Stochastic Lotka–Volterra Food Chains with
Intraspecific Competition", Bull. Math. Biol. 80 (2018), 2527–2560,
doi:10.1007/s11538-018-0468-5; arXiv:1704.07501, Section 1, (1.3), (3.2) and (3.5).
-/

@[expose] public section

namespace Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain

open MeasureTheory
open scoped BigOperators ENNReal NNReal

/-- **Stochastic food-chain parameters.** A number of species `n ≥ 2`, the prey growth rate
`a₁₀ > 0`, death rates `aᵢ₀ > 0` for the predators `0 < i < n`, intraspecific competition
rates `aᵢᵢ > 0` for every species, predation rates `aᵢ,ᵢ₊₁ > 0` below the top predator and
`0` for it, conversion rates `aᵢ,ᵢ₋₁ > 0` for the predators, and a noise factor matrix `Γ`
of size `n × n`, with `E = ΓᵀB`. Coefficients are indexed by `ℕ` (`0`-based); `death 0` and
`conv 0` are unused. -/
structure FoodChainParams where
  /-- Number of species. -/
  n : ℕ
  /-- At least prey and one predator. -/
  hn : 2 ≤ n
  /-- Prey per-capita growth rate `a₁₀`. -/
  growth : ℝ
  /-- Predator death rates `a_{i0}` for `0 < i` (index `0` unused). -/
  death : ℕ → ℝ
  /-- Intraspecific competition rates `a_{ii}`. -/
  comp : ℕ → ℝ
  /-- Predation rates `a_{i,i+1}` (`pred i = 0` at the top). -/
  pred : ℕ → ℝ
  /-- Conversion rates `a_{i,i-1}` for `0 < i` (index `0` unused). -/
  conv : ℕ → ℝ
  /-- Noise factor matrix. -/
  Gamma : Matrix (Fin n) (Fin n) ℝ
  /-- Prey growth is positive. -/
  hgrowth : 0 < growth
  /-- Predator death rates are positive. -/
  hdeath : ∀ i : ℕ, 0 < i → i < n → 0 < death i
  /-- Intraspecific competition is positive for every species. -/
  hcomp : ∀ i : ℕ, i < n → 0 < comp i
  /-- Predation rates are positive below the top predator. -/
  hpred : ∀ i : ℕ, i + 1 < n → 0 < pred i
  /-- The top predator is eaten by nothing: `a_{n,n+1} = 0`. -/
  hpredLast : ∀ i : ℕ, i + 1 = n → pred i = 0
  /-- Conversion rates are positive. -/
  hconv : ∀ i : ℕ, 0 < i → i < n → 0 < conv i

/-- **Species densities.** A state assigns a real density `x i` to each species `i : Fin n`. -/
abbrev State (p : FoodChainParams) : Type := Fin p.n → ℝ

namespace FoodChainParams

/-- **Noise covariance.** The matrix `Σ = ΓᵀΓ`. -/
noncomputable def cov (p : FoodChainParams) : Matrix (Fin p.n) (Fin p.n) ℝ :=
  p.Gamma.transpose * p.Gamma

/-- **Diagonal noise intensity.** For `i < n`, `σᵢᵢ` is the diagonal entry `Σ i i` of
`Σ = ΓᵀΓ`. -/
noncomputable def noiseDiag (p : FoodChainParams) (i : ℕ) (hi : i < p.n) : ℝ :=
  p.cov ⟨i, hi⟩ ⟨i, hi⟩

/-- **Noise-corrected prey growth rate.** `ã₁₀ = a₁₀ - σ₁₁/2`, with `σ₁₁` the diagonal noise
intensity of the prey. -/
noncomputable def rateGrowth (p : FoodChainParams) : ℝ :=
  p.growth - p.noiseDiag 0 (by have h2 := p.hn; omega) / 2

/-- **Noise-corrected predator death rate.** For `i < n`, `ãᵢ₀ = aᵢ₀ + σᵢᵢ/2`, with `σᵢᵢ` the
diagonal noise intensity of species `i`. -/
noncomputable def rateDeath (p : FoodChainParams) (i : ℕ) (hi : i < p.n) : ℝ :=
  p.death i + p.noiseDiag i hi / 2

/-- **Per-capita drift.** For species `i < n` at the state `x`, `fᵢ(x)` is `a₁₀` for the prey
or `-aᵢ₀` for a predator, plus `aᵢ,ᵢ₋₁xᵢ₋₁` when `0 < i`, minus `aᵢᵢxᵢ`, minus `aᵢ,ᵢ₊₁xᵢ₊₁` when
`i + 1 < n`. For the prey this is `a₁₀ - a₁₁x₁ - a₁₂x₂` in the source's numbering. -/
noncomputable def drift (p : FoodChainParams) (i : ℕ) (hi : i < p.n)
    (x : State p) : ℝ :=
  (if i = 0 then p.growth else -p.death i)
    + (if h : 0 < i then p.conv i * x ⟨i - 1, by omega⟩ else 0)
    - p.comp i * x ⟨i, hi⟩
    - (if h : i + 1 < p.n then p.pred i * x ⟨i + 1, h⟩ else 0)

/-- **Matrix of the tridiagonal system (1.3).** The `j × j` matrix whose entry in row `r` and
column `c` is `aᵣ,ᵣ₋₁` (`conv r`) when `c + 1 = r`, `-aᵣ,ᵣ₊₁` (`-pred r`) when `r + 1 = c`,
`-aᵣᵣ` (`-comp r`) when `c = r`, and `0` otherwise. -/
noncomputable def chainMatrix (p : FoodChainParams) (j : ℕ) :
    Matrix (Fin j) (Fin j) ℝ :=
  fun r c =>
    if c.val + 1 = r.val then p.conv r.val
    else if r.val + 1 = c.val then -(p.pred r.val)
    else if c = r then -(p.comp r.val)
    else 0

/-- **Right-hand side of the system (1.3).** For `j ≤ n`, the vector of length `j` whose
entry is `-ã₁₀` in row `0` and `ãᵣ₀` (`rateDeath r`) in row `r > 0`. -/
noncomputable def chainRHS (p : FoodChainParams) (j : ℕ) (hj : j ≤ p.n) :
    Fin j → ℝ :=
  fun r =>
    if r.val = 0 then -(p.rateGrowth)
    else p.rateDeath r.val (lt_of_lt_of_le r.2 hj)

/-- **Solution of the system (1.3).** For `j ≤ n`, `x⁽ʲ⁾ = M⁻¹b`, where `M` is the matrix and
`b` the right-hand side of (1.3) and `M⁻¹` is Mathlib's total matrix inverse: the inverse of
`M` when `det M` is a unit, and `0` otherwise, in which case `x⁽ʲ⁾ = 0`. -/
noncomputable def chainSol (p : FoodChainParams) (j : ℕ) (hj : j ≤ p.n) :
    Fin j → ℝ :=
  Matrix.mulVec ((p.chainMatrix j)⁻¹) (p.chainRHS j hj)

/-- **Invasion rate.** For `k < n`, the rate is `ã₁₀` when `k = 0`, and
`-ãₖ₀ + aₖ,ₖ₋₁x⁽ᵏ⁾ₖ₋₁` when `k > 0`, with `x⁽ᵏ⁾` the solution of the system (1.3) of size `k`.
In the source's numbering, `invasionRate k` is `I_{k+1}`. -/
noncomputable def invasionRate (p : FoodChainParams) (k : ℕ)
    (hk : k < p.n) : ℝ :=
  if h : k = 0 then p.rateGrowth
  else -p.rateDeath k hk + p.conv k * p.chainSol k (le_of_lt hk) ⟨k - 1, by
    have hk0 : 0 < k := Nat.pos_of_ne_zero h
    omega⟩

/-- **Forward-sweep coefficients (3.2).** `c₀ = a₀₁/a₀₀` (`pred 0 / comp 0`) and
`cᵢ₊₁ = aᵢ₊₁,ᵢ₊₂/(aᵢ₊₁,ᵢ₊₁ + aᵢ₊₁,ᵢcᵢ)`, with Lean's convention that division by `0` gives `0`.
In the source's numbering `sweepC i` is `c'ᵢ₊₁`, so `c'₁ = a₁₂/a₁₁` and
`c'ⱼ = aⱼ,ⱼ₊₁/(aⱼⱼ + aⱼ,ⱼ₋₁c'ⱼ₋₁)`. -/
noncomputable def sweepC (p : FoodChainParams) : ℕ → ℝ
  | 0 => p.pred 0 / p.comp 0
  | i + 1 => p.pred (i + 1) / (p.comp (i + 1) + p.conv (i + 1) * sweepC p i)

/-- **Transition probability.** For a family of paths `X` indexed by initial conditions, a
probability `P`, a time `t` and an initial condition `x`, `P(t, x, ·)` is the image measure of
`P` under `ω ↦ Xˣ(t)(ω)`, that is `Measure.map (fun ω => X x ω t) P`, the zero measure when that
map is not almost everywhere measurable. -/
noncomputable def transProb (p : FoodChainParams) {Ω : Type*}
    [MeasurableSpace Ω] (X : State p → Ω → ℝ≥0 → State p) (P : Measure Ω)
    (t : ℝ≥0) (x : State p) : Measure (State p) :=
  Measure.map (fun ω => X x ω t) P

/-- **Projected transition probability.** For `m ≤ n`, the image measure of `P` under
`ω ↦ (Xˣ₁(t)(ω), …, Xˣₘ(t)(ω))`, the projection of `Xˣ(t)` onto its first `m` coordinates
(the zero measure when that map is not almost everywhere measurable). -/
noncomputable def projTransProb (p : FoodChainParams) {Ω : Type*}
    [MeasurableSpace Ω] (X : State p → Ω → ℝ≥0 → State p) (P : Measure Ω)
    (m : ℕ) (hm : m ≤ p.n) (t : ℝ≥0) (x : State p) : Measure (Fin m → ℝ) :=
  Measure.map
    (fun ω => fun i : Fin m => X x ω t ⟨i.val, lt_of_lt_of_le i.2 hm⟩) P

/-- **Time average.** For a path `Y ω` and a species `i`, the value at time `t` is
`t⁻¹ ∫₀ᵗ Yᵢ(s) ds`, with Mathlib's conventions: the interval integral is `0` when the integrand
is not integrable, and `t⁻¹ = 0` at `t = 0`. -/
noncomputable def timeAvg (p : FoodChainParams) {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → ℝ≥0 → State p) (ω : Ω) (i : Fin p.n) (t : ℝ≥0) : ℝ :=
  (t : ℝ)⁻¹ * ∫ s in (0 : ℝ)..(t : ℝ), Y ω s.toNNReal i ∂volume

instance isFiniteMeasure_transProb (p : FoodChainParams) {Ω : Type*} [MeasurableSpace Ω]
    (X : State p → Ω → ℝ≥0 → State p) (P : Measure Ω) [IsFiniteMeasure P] (t : ℝ≥0)
    (x : State p) : IsFiniteMeasure (p.transProb X P t x) := by
  unfold transProb
  infer_instance

end FoodChainParams

end Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain
