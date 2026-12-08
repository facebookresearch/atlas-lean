/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Invasion-rate classification of stochastic Lotka–Volterra food chains

For `n ≥ 2` species with densities `X₁` (prey) and `X₂, …, Xₙ` (predators),
`dX₁ = X₁(a₁₀ - a₁₁X₁ - a₁₂X₂)dt + X₁dE₁` and
`dXᵢ = Xᵢ(-aᵢ₀ + aᵢ,ᵢ₋₁Xᵢ₋₁ - aᵢᵢXᵢ - aᵢ,ᵢ₊₁Xᵢ₊₁)dt + XᵢdEᵢ`,
with `aₙ,ₙ₊₁ = 0`, all other `aᵢⱼ > 0`, and `E = ΓᵀB` for a standard Brownian
motion `B`, with covariance `Σ = ΓᵀΓ`. With noise-corrected rates
`ã₁₀ = a₁₀ - σ₁₁/2`, `ãⱼ₀ = aⱼ₀ + σⱼⱼ/2`, the tridiagonal systems (1.3) have
unique solutions `x⁽ʲ⁾`, and the invasion rates
`I₁ = ã₁₀`, `Iⱼ₊₁ = -ãⱼ₊₁,₀ + aⱼ₊₁,ⱼx⁽ʲ⁾ⱼ` classify persistence and extinction:
if `Iₙ > 0` the chain persists with time averages `x⁽ⁿ⁾`, and exponentially fast
total-variation convergence when `Σ` is positive definite; if
`Iⱼ* > 0 > Iⱼ*₊₁` the top species go extinct exponentially fast while the
subchain persists. Theorem 1.1(i)–(ii) and Proposition 3.1 of the source.

Sources: A. Hening and D. H. Nguyen, "Persistence in Stochastic Lotka–Volterra
Food Chains with Intraspecific Competition", Bull. Math. Biol. 80 (2018),
2527–2560, doi:10.1007/s11538-018-0468-5; arXiv:1704.07501,
doi:10.48550/arXiv.1704.07501.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Defs.Filter

@[expose] public section

namespace WantedExt.Biology.StochasticLotkaVolterraFoodChainWanted

open MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ENNReal NNReal

/-- **Stochastic food-chain parameters.** Species `0` is the prey; species
`1, …, n - 1` are predators, each eating the one below. Coefficients are
`ℕ`-indexed (`death 0` and `conv 0` are unused); `Gamma` is the noise factor
with `E = ΓᵀB`. -/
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

/-- Species densities. -/
abbrev State (p : FoodChainParams) : Type := Fin p.n → ℝ

namespace FoodChainParams

/-- Covariance matrix `Σ = ΓᵀΓ`. -/
noncomputable def cov (p : FoodChainParams) : Matrix (Fin p.n) (Fin p.n) ℝ :=
  p.Gamma.transpose * p.Gamma

/-- Diagonal noise intensity `σ_{ii}`. -/
noncomputable def noiseDiag (p : FoodChainParams) (i : ℕ) (hi : i < p.n) : ℝ :=
  p.cov ⟨i, hi⟩ ⟨i, hi⟩

/-- Noise-corrected prey growth rate `ã₁₀ = a₁₀ - σ₁₁/2`. -/
noncomputable def rateGrowth (p : FoodChainParams) : ℝ :=
  p.growth - p.noiseDiag 0 (by have h2 := p.hn; omega) / 2

/-- Noise-corrected predator death rate `ã_{i0} = a_{i0} + σ_{ii}/2`. -/
noncomputable def rateDeath (p : FoodChainParams) (i : ℕ) (hi : i < p.n) : ℝ :=
  p.death i + p.noiseDiag i hi / 2

/-- Per-capita drift `fᵢ(x)`: `a₁₀ - a₁₁x₁ - a₁₂x₂` for the prey and
`-aᵢ₀ + aᵢ,ᵢ₋₁xᵢ₋₁ - aᵢᵢxᵢ - aᵢ,ᵢ₊₁xᵢ₊₁` for predators (`0`-indexed). -/
noncomputable def drift (p : FoodChainParams) (i : ℕ) (hi : i < p.n)
    (x : State p) : ℝ :=
  (if i = 0 then p.growth else -p.death i)
    + (if h : 0 < i then p.conv i * x ⟨i - 1, by omega⟩ else 0)
    - p.comp i * x ⟨i, hi⟩
    - (if h : i + 1 < p.n then p.pred i * x ⟨i + 1, h⟩ else 0)

/-- Tridiagonal `j × j` matrix of the linear system (1.3): `-a_{ii}` on the
diagonal, `a_{i,i-1}` below it, `-a_{i,i+1}` above it. -/
noncomputable def chainMatrix (p : FoodChainParams) (j : ℕ) :
    Matrix (Fin j) (Fin j) ℝ :=
  fun r c =>
    if c.val + 1 = r.val then p.conv r.val
    else if r.val + 1 = c.val then -(p.pred r.val)
    else if c = r then -(p.comp r.val)
    else 0

/-- Right-hand side of (1.3): `-ã₁₀` in row `0`, `ã_{i0}` below. -/
noncomputable def chainRHS (p : FoodChainParams) (j : ℕ) (hj : j ≤ p.n) :
    Fin j → ℝ :=
  fun r =>
    if r.val = 0 then -(p.rateGrowth)
    else p.rateDeath r.val (lt_of_lt_of_le r.2 hj)

/-- Solution `x⁽ʲ⁾` of (1.3), via the total matrix inverse. The theorem records
that the matrix is a unit, so this is the unique solution. -/
noncomputable def chainSol (p : FoodChainParams) (j : ℕ) (hj : j ≤ p.n) :
    Fin j → ℝ :=
  Matrix.mulVec ((p.chainMatrix j)⁻¹) (p.chainRHS j hj)

/-- Invasion rate of species `k` (`0`-indexed): `I₁ = ã₁₀` for the prey and
`I_{k+1} = -ã_{k+1,0} + a_{k+1,k} x⁽ᵏ⁾_k` for predators. -/
noncomputable def invasionRate (p : FoodChainParams) (k : ℕ)
    (hk : k < p.n) : ℝ :=
  if h : k = 0 then p.rateGrowth
  else -p.rateDeath k hk + p.conv k * p.chainSol k (le_of_lt hk) ⟨k - 1, by
    have hk0 : 0 < k := Nat.pos_of_ne_zero h
    omega⟩

/-- Forward-sweep coefficients `c'_i` from (3.2) (`0`-indexed):
`c'_0 = a₁₂/a₁₁` and `c'_{i} = a_{i+1,i+2}/(a_{i+1,i+1} + a_{i+1,i}c'_{i-1})`. -/
noncomputable def sweepC (p : FoodChainParams) : ℕ → ℝ
  | 0 => p.pred 0 / p.comp 0
  | i + 1 => p.pred (i + 1) / (p.comp (i + 1) + p.conv (i + 1) * sweepC p i)

/-- Transition probabilities `P(t, x, ·)`: the law of `Xˣ(t)` under `P`. -/
noncomputable def transProb (p : FoodChainParams) {Ω : Type*}
    [MeasurableSpace Ω] (X : State p → Ω → ℝ≥0 → State p) (P : Measure Ω)
    (t : ℝ≥0) (x : State p) : Measure (State p) :=
  Measure.map (fun ω => X x ω t) P

/-- Projected transition probability: the law of `(Xˣ₁(t), …, Xˣ_m(t))`,
the projection of `Xˣ(t)` onto the first `m` coordinates, under `P`. -/
noncomputable def projTransProb (p : FoodChainParams) {Ω : Type*}
    [MeasurableSpace Ω] (X : State p → Ω → ℝ≥0 → State p) (P : Measure Ω)
    (m : ℕ) (hm : m ≤ p.n) (t : ℝ≥0) (x : State p) : Measure (Fin m → ℝ) :=
  Measure.map
    (fun ω => fun i : Fin m => X x ω t ⟨i.val, lt_of_lt_of_le i.2 hm⟩) P

/-- Persistence in probability of the subchain `X₁, …, X_m` (Definition 1.4):
for every `ε > 0` one compact `K` in the open orthant `(0, ∞)^m` works for
every strictly positive initial condition, capturing instantaneous
probability at least `1 - ε` in the liminf over all large times. Only the
projected subchain is tested; the higher coordinates are unconstrained. The
source's display is garbled (a stray `ds` and no integral); this is the
pointwise form its proof of Theorem 1.1(iii) establishes. -/
def persistentInProb (p : FoodChainParams) {Ω : Type*} [MeasurableSpace Ω]
    (X : State p → Ω → ℝ≥0 → State p) (P : Measure Ω)
    (m : ℕ) (hm : m ≤ p.n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set (Fin m → ℝ), IsCompact K ∧
    K ⊆ {y | ∀ i : Fin m, 0 < y i} ∧
    ∀ x : State p, (∀ i : Fin p.n, 0 < x i) →
      ENNReal.ofReal (1 - ε) ≤
        Filter.liminf (fun t : ℝ≥0 => p.projTransProb X P m hm t x K)
          Filter.atTop

/-- Time average `(1/t) ∫₀ᵗ Yᵢ(s) ds` of species `i` along a path. -/
noncomputable def timeAvg (p : FoodChainParams) {Ω : Type*} [MeasurableSpace Ω]
    (Y : Ω → ℝ≥0 → State p) (ω : Ω) (i : Fin p.n) (t : ℝ≥0) : ℝ :=
  (t : ℝ)⁻¹ * ∫ s in (0 : ℝ)..(t : ℝ), Y ω s.toNNReal i ∂volume

/-- Weak solution of the food-chain SDE (1.2) from `x`, in integrated-log form:
jointly measurable, starting at `x`, strictly positive with continuous paths,
and almost surely `log Xᵢ(t) = log xᵢ + ∫₀ᵗ (fᵢ(X(s)) - σ_{ii}/2) ds + Eᵢ(t)`,
with `Eᵢ(t) = ∑ₖ Γₖᵢ(Bₖ(t) - Bₖ(0))`. This is (1.2) by Itô's formula
(Remark 2.2 of the source). -/
def IsFoodChainSolution (p : FoodChainParams) {Ω : Type*} [MeasurableSpace Ω]
    (B : Fin p.n → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (Y : Ω → ℝ≥0 → State p) (x : State p) : Prop :=
  Measurable (Function.uncurry Y) ∧
  ∀ᵐ ω ∂P, Y ω 0 = x ∧
    (∀ t : ℝ≥0, ∀ i : Fin p.n, 0 < Y ω t i) ∧
    Continuous (Y ω) ∧
    ∀ (t : ℝ≥0) (i : ℕ) (hi : i < p.n),
      IntervalIntegrable
        (fun s : ℝ => p.drift i hi (Y ω s.toNNReal) - p.noiseDiag i hi / 2)
        volume 0 (t : ℝ) ∧
      Real.log (Y ω t ⟨i, hi⟩) = Real.log (x ⟨i, hi⟩)
        + ∫ s in (0 : ℝ)..(t : ℝ),
          (p.drift i hi (Y ω s.toNNReal) - p.noiseDiag i hi / 2) ∂volume
        + ∑ k : Fin p.n, p.Gamma k ⟨i, hi⟩ * (B k t ω - B k 0 ω)

end FoodChainParams

/-- Total variation distance `‖μ, ν‖_TV = sup_A |μ(A) - ν(A)|`
(Definition 1.1). -/
noncomputable def tvDist {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) : ℝ :=
  sSup ((fun A : Set α => |((μ A).toReal - (ν A).toReal)|) '' {A | MeasurableSet A})

/-- **Invasion-rate classification of stochastic food chains.** Let the
interaction coefficients be positive (`FoodChainParams`), let `B` be a vector
of independent Brownian motions (`hB`, `hindep`), and let `Xˣ` weakly solve the
food-chain SDE (1.2) from each strictly positive `x` (`hsol`). Then each
tridiagonal system (1.3) has a unique solution; the last component satisfies
`x⁽ᵏ⁺¹⁾_{k+1} = I_{k+1}/(a_{k+1,k+1} + a_{k+1,k}c'_k)` with `c'_k > 0`, hence
is positive exactly when `I_{k+1} > 0` (Proposition 3.1); and from every
strictly positive initial condition: (1) if `Iₙ > 0` the chain is persistent
in probability with time averages converging almost surely to the positive
vector `x⁽ⁿ⁾`, and if moreover `Σ` is positive definite there is a unique
invariant probability measure on `(0, ∞)ⁿ` to which the transition
probabilities converge weakly (strong stochastic persistence) and
exponentially fast in total variation; (2) if `I_{j*} > 0 > I_{j*+1}` (with
`I₀ > 0` by convention) then `X_{j*+1}, …, Xₙ` go extinct almost surely with
exponential rates `I_{j*+1}, -ã_{j*+2,0}, …, -ã_{n0}` (as logarithmic limits),
the subchain `X₁, …, X_{j*}` is persistent in probability, and the time
averages converge to `x⁽ʲ*⁾` on the subchain and to `0` above it.

The solution is specified in integrated-log form, equivalent to (1.2) by
Itô's formula; persistence in probability uses the pointwise
instantaneous-probability form (one compact set in the open orthant, uniform
over strictly positive initial conditions, with the liminf over all large
times); the weak-convergence clause is part of strong stochastic
persistence (Definition 1.2), implied by total-variation convergence.

Sources: A. Hening and D. H. Nguyen, "Persistence in Stochastic Lotka–Volterra
Food Chains with Intraspecific Competition", Bull. Math. Biol. 80 (2018),
2527–2560, doi:10.1007/s11538-018-0468-5, Theorem 1.1(i)–(ii);
arXiv:1704.07501, doi:10.48550/arXiv.1704.07501, Theorem 1.1 and
Proposition 3.1. -/
public theorem_wanted invasion_rate_classification
    (p : FoodChainParams)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Fin p.n → ℝ≥0 → Ω → ℝ)
    (X : State p → Ω → ℝ≥0 → State p)
    (hB : ∀ k : Fin p.n, IsBrownianReal (B k) P)
    (hindep : iIndepFun
      (fun k : Fin p.n => fun ω : Ω => fun t : ℝ≥0 => B k t ω) P)
    (hsol : ∀ x : State p, (∀ i : Fin p.n, 0 < x i) →
      p.IsFoodChainSolution B P (X x) x) :
    (∀ j : ℕ, ∀ hj1 : 1 ≤ j, ∀ hj : j ≤ p.n,
      IsUnit (p.chainMatrix j).det ∧
      Matrix.mulVec (p.chainMatrix j) (p.chainSol j hj) = p.chainRHS j hj ∧
      (∀ y : Fin j → ℝ, Matrix.mulVec (p.chainMatrix j) y = p.chainRHS j hj →
        y = p.chainSol j hj)) ∧
    (∀ k : ℕ, ∀ hk : k + 1 ≤ p.n, ∀ hk1 : 1 ≤ k,
      0 < p.sweepC (k - 1) ∧
      p.chainSol (k + 1) hk ⟨k, by omega⟩ =
        p.invasionRate k (by omega) /
          (p.comp k + p.conv k * p.sweepC (k - 1)) ∧
      (0 < p.chainSol (k + 1) hk ⟨k, by omega⟩ ↔
        0 < p.invasionRate k (by omega))) ∧
    ∀ x : State p, ∀ hx : ∀ i : Fin p.n, 0 < x i,
      (0 < p.invasionRate (p.n - 1) (by have h2 := p.hn; omega) →
        p.persistentInProb X P p.n (le_refl p.n) ∧
        (∀ᵐ ω ∂P, ∀ i : Fin p.n,
          Filter.Tendsto (fun t : ℝ≥0 => p.timeAvg (X x) ω i t) Filter.atTop
            (𝓝 (p.chainSol p.n (le_refl p.n) ⟨i.val, i.2⟩))) ∧
        (∀ i : Fin p.n, 0 < p.chainSol p.n (le_refl p.n) ⟨i.val, i.2⟩) ∧
        (Matrix.PosDef p.cov →
          ∃ π : Measure (State p),
            IsProbabilityMeasure π ∧
            (∀ᵐ y ∂π, ∀ i : Fin p.n, 0 < y i) ∧
            (∀ t : ℝ≥0, Measure.bind π (p.transProb X P t) = π) ∧
            (∀ π' : Measure (State p), IsProbabilityMeasure π' →
              (∀ᵐ y ∂π', ∀ i : Fin p.n, 0 < y i) →
              (∀ t : ℝ≥0, Measure.bind π' (p.transProb X P t) = π') →
              π' = π) ∧
            (∃ rate : ℝ, 0 < rate ∧ ∀ z : State p, (∀ i, 0 < z i) →
              ∃ C : ℝ, ∀ t : ℝ≥0,
                tvDist (p.transProb X P t z) π ≤
                  C * Real.exp (-rate * (t : ℝ))) ∧
            (∀ z : State p, (∀ i, 0 < z i) → ∀ f : State p → ℝ,
              Continuous f → (∀ y, |f y| ≤ 1) →
              Filter.Tendsto
                (fun t : ℝ≥0 => ∫ y, f y ∂(p.transProb X P t z))
                Filter.atTop (𝓝 (∫ y, f y ∂π))))) ∧
      ∀ jstar : ℕ, ∀ hj : jstar < p.n,
        (jstar = 0 ∨ 0 < p.invasionRate (jstar - 1) (by omega)) →
        p.invasionRate jstar hj < 0 →
        (∀ i : Fin p.n, jstar ≤ i.val →
          ∀ᵐ ω ∂P, Filter.Tendsto (fun t : ℝ≥0 => (X x) ω t i) Filter.atTop (𝓝 0) ∧
            Filter.Tendsto
              (fun t : ℝ≥0 => Real.log ((X x) ω t i) / (t : ℝ)) Filter.atTop
              (𝓝 (if i.val = jstar then p.invasionRate jstar hj
                else -(p.rateDeath i.val i.2)))) ∧
        (1 ≤ jstar → p.persistentInProb X P jstar (le_of_lt hj)) ∧
        (∀ᵐ ω ∂P, ∀ i : Fin p.n,
          Filter.Tendsto (fun t : ℝ≥0 => p.timeAvg (X x) ω i t) Filter.atTop
            (𝓝 (if h : i.val < jstar then
              p.chainSol jstar (le_of_lt hj) ⟨i.val, h⟩ else 0)))

end WantedExt.Biology.StochasticLotkaVolterraFoodChainWanted
