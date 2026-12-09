/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain
public import MathlibExt.Probability.TotalVariationDistance
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Defs.Filter

/-!
# Invasion-rate classification of stochastic Lotka–Volterra food chains

The classification of persistence and extinction for the stochastic Lotka–Volterra food chain
of `Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain` by its invasion rates, with the
two notions it uses: weak solutions in integrated-log form and persistence in probability.

Sources: A. Hening and D. H. Nguyen, "Persistence in Stochastic Lotka–Volterra
Food Chains with Intraspecific Competition", Bull. Math. Biol. 80 (2018),
2527–2560, doi:10.1007/s11538-018-0468-5; arXiv:1704.07501,
doi:10.48550/arXiv.1704.07501.
-/

@[expose] public section

namespace WantedExt.Biology.StochasticLotkaVolterraFoodChainWanted

open MeasureTheory ProbabilityTheory
open Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain
open MathlibExt.Probability.TotalVariationDistance
open scoped Topology BigOperators ENNReal NNReal

/-- **Persistence in probability** of the subchain `X₁, …, X_m` (Definition 1.4, uniform
form): for every `ε > 0` there is one compact set `K` in the open orthant `(0, ∞)^m` such that,
for every strictly positive initial condition `x`, the projected transition probabilities
satisfy `liminf_{t → ∞} P(t, x, K) ≥ 1 - ε`. Only the projected subchain is tested; the higher
coordinates are unconstrained. The uniformity over initial conditions is the form of display
(A.7) in the source's proofs of Theorem 1.1(i)–(ii). -/
def persistentInProb (p : FoodChainParams) {Ω : Type*} [MeasurableSpace Ω]
    (X : State p → Ω → ℝ≥0 → State p) (P : Measure Ω)
    (m : ℕ) (hm : m ≤ p.n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set (Fin m → ℝ), IsCompact K ∧
    K ⊆ {y | ∀ i : Fin m, 0 < y i} ∧
    ∀ x : State p, (∀ i : Fin p.n, 0 < x i) →
      ENNReal.ofReal (1 - ε) ≤
        Filter.liminf (fun t : ℝ≥0 => p.projTransProb X P m hm t x K)
          Filter.atTop

/-- **Weak solution of the food-chain SDE (1.2)** from `x`, in integrated-log form: `Y` is
jointly measurable, and almost surely `Y(0) = x`, every coordinate of `Y(t)` is strictly
positive, the path is continuous, and for every time `t` and species `i` the integrand
`fᵢ(Y(s)) - σᵢᵢ/2` is interval integrable on `[0, t]` with
`log Yᵢ(t) = log xᵢ + ∫₀ᵗ (fᵢ(Y(s)) - σᵢᵢ/2) ds + Eᵢ(t)`, where `Eᵢ(t) = ∑ₖ Γₖᵢ(Bₖ(t) - Bₖ(0))`. -/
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

/-- **Invasion-rate classification of stochastic food chains.** Let the
interaction coefficients be positive (`FoodChainParams`), let `B` be a vector
of independent Brownian motions (`hB`, `hindep`), and let `Xˣ` weakly solve the
food-chain SDE (1.2) from each strictly positive `x` (`hsol`). Then each
tridiagonal system (1.3) has a unique solution; the last component satisfies
`x⁽ᵏ⁺¹⁾_{k+1} = I_{k+1}/(a_{k+1,k+1} + a_{k+1,k}c'_k)` (Proposition 3.1), where `c'_k > 0`,
hence it is positive exactly when `I_{k+1} > 0`; and from every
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

The solution is specified in integrated-log form (`IsFoodChainSolution`), and persistence in
probability in the uniform form of `persistentInProb`. The weak-convergence clause is stated
beside the total-variation clause. Positivity of `c'_k` is derived here from the positive
coefficients; the source's proof of Proposition 3.1 gives `c'_k ≥ 0`.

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
      IsFoodChainSolution p B P (X x) x) :
    (∀ j : ℕ, ∀ hj1 : 1 ≤ j, ∀ hj : j ≤ p.n,
      IsUnit (p.chainMatrix j).det ∧
      Matrix.mulVec (p.chainMatrix j) (p.chainSol j hj) = p.chainRHS j hj ∧
      (∀ y : Fin j → ℝ, Matrix.mulVec (p.chainMatrix j) y = p.chainRHS j hj →
        y = p.chainSol j hj)) ∧
    (∀ k : ℕ, ∀ hk : k + 1 ≤ p.n, ∀ hk1 : 1 ≤ k,
      0 < p.sweepC (k - 1) ∧
      p.chainSol (k + 1) hk ⟨k, Nat.lt_succ_self k⟩ =
        p.invasionRate k (Nat.lt_of_succ_le hk) /
          (p.comp k + p.conv k * p.sweepC (k - 1)) ∧
      (0 < p.chainSol (k + 1) hk ⟨k, Nat.lt_succ_self k⟩ ↔
        0 < p.invasionRate k (Nat.lt_of_succ_le hk))) ∧
    ∀ x : State p, ∀ hx : ∀ i : Fin p.n, 0 < x i,
      (0 < p.invasionRate (p.n - 1)
        (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two p.hn) Nat.zero_lt_one) →
        persistentInProb p X P p.n (le_refl p.n) ∧
        (∀ᵐ ω ∂P, ∀ i : Fin p.n,
          Filter.Tendsto (fun t : ℝ≥0 => p.timeAvg (X x) ω i t) Filter.atTop
            (𝓝 (p.chainSol p.n (le_refl p.n) ⟨i.val, i.2⟩))) ∧
        (∀ i : Fin p.n, 0 < p.chainSol p.n (le_refl p.n) ⟨i.val, i.2⟩) ∧
        (Matrix.PosDef p.cov →
          ∃ π : Measure (State p),
            ∃ _ : IsProbabilityMeasure π,
            (∀ᵐ y ∂π, ∀ i : Fin p.n, 0 < y i) ∧
            (∀ t : ℝ≥0, Measure.bind π (p.transProb X P t) = π) ∧
            (∀ π' : Measure (State p), IsProbabilityMeasure π' →
              (∀ᵐ y ∂π', ∀ i : Fin p.n, 0 < y i) →
              (∀ t : ℝ≥0, Measure.bind π' (p.transProb X P t) = π') →
              π' = π) ∧
            (∃ rate : ℝ, 0 < rate ∧ ∀ z : State p, (∀ i, 0 < z i) →
              ∃ C : ℝ, ∀ t : ℝ≥0,
                totalVariationDist (p.transProb X P t z) π ≤
                  C * Real.exp (-rate * (t : ℝ))) ∧
            (∀ z : State p, (∀ i, 0 < z i) → ∀ f : State p → ℝ,
              Continuous f → (∀ y, |f y| ≤ 1) →
              Filter.Tendsto
                (fun t : ℝ≥0 => ∫ y, f y ∂(p.transProb X P t z))
                Filter.atTop (𝓝 (∫ y, f y ∂π))))) ∧
      ∀ jstar : ℕ, ∀ hj : jstar < p.n,
        (jstar = 0 ∨ 0 < p.invasionRate (jstar - 1)
          (Nat.lt_of_le_of_lt (Nat.sub_le jstar 1) hj)) →
        p.invasionRate jstar hj < 0 →
        (∀ i : Fin p.n, jstar ≤ i.val →
          ∀ᵐ ω ∂P, Filter.Tendsto (fun t : ℝ≥0 => (X x) ω t i) Filter.atTop (𝓝 0) ∧
            Filter.Tendsto
              (fun t : ℝ≥0 => Real.log ((X x) ω t i) / (t : ℝ)) Filter.atTop
              (𝓝 (if i.val = jstar then p.invasionRate jstar hj
                else -(p.rateDeath i.val i.2)))) ∧
        (1 ≤ jstar → persistentInProb p X P jstar (le_of_lt hj)) ∧
        (∀ᵐ ω ∂P, ∀ i : Fin p.n,
          Filter.Tendsto (fun t : ℝ≥0 => p.timeAvg (X x) ω i t) Filter.atTop
            (𝓝 (if h : i.val < jstar then
              p.chainSol jstar (le_of_lt hj) ⟨i.val, h⟩ else 0)))

end WantedExt.Biology.StochasticLotkaVolterraFoodChainWanted
