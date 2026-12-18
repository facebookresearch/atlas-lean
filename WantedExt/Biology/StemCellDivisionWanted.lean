/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.BranchingProcess.LinearBirthDeath
public import MathlibExt.Probability.BranchingProcess.LinearBirthDeathTransition
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Domains.Biology.Dynamics.StemCellDivisionStemCellDivisionModel

/-! # Symmetric and asymmetric stem-cell division -/

@[expose] public section

namespace WantedExt.Biology.StemCellDivisionWanted

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- For `0 < lam`, `0 ≤ rPlus`, `0 ≤ rMinus` and `0 ≤ t`, the mean of Kendall's one-founder
law with birth rate `rPlus * lam` and death rate `rMinus * lam` at time `t` is
`exp ((rPlus - rMinus) * lam * t)`: the series of `n * prob (rPlus * lam) (rMinus * lam) t n`
over `n` sums to `exp ((rPlus - rMinus) * lam * t)`. -/
theorem hasSum_one_founder_mean (lam rPlus rMinus t : ℝ) (hRate : 0 < lam)
    (hPlus : 0 ≤ rPlus) (hMinus : 0 ≤ rMinus) (ht : 0 ≤ t) :
    HasSum (fun n : ℕ => (n : ℝ) *
      MathlibExt.Probability.LinearBirthDeath.prob (rPlus * lam) (rMinus * lam) t n)
      (Real.exp ((rPlus - rMinus) * lam * t)) := by
  simpa only [sub_mul] using MathlibExt.Probability.LinearBirthDeath.hasSum_mul_prob
    (mul_nonneg hPlus hRate.le) (mul_nonneg hMinus hRate.le) ht

/-- Stem-cell division model with general fate probabilities. In the division model with lifetimes
of rate `λ` and fate probabilities `rPlus`, $1-\mathit{rPlus}-\mathit{rMinus}$ and `rMinus`, for any
finite initial count `N₀` the stem count is a time-homogeneous Markov birth–death process: its
transition probabilities are the convolutions of Kendall's law with birth rate
$\mathit{rPlus} \cdot \lambda$ and death rate $\mathit{rMinus} \cdot \lambda$ per cell, its
generator has birth rate $\mathit{rPlus} \cdot \lambda \cdot n$ and death rate
$\mathit{rMinus} \cdot \lambda \cdot n$, and its integrable count has mean
$N_0 \cdot \exp((\mathit{rPlus}-\mathit{rMinus}) \cdot \lambda \cdot t)$. Homeostatic criticality is
the positive balance $\mathit{rPlus} = \mathit{rMinus} = r > 0$, under which this mean stays `N₀`.

These clauses are derived here: Klein and Simons (Development 138 (2011), Box 2) and Clayton et al.
(Nature 446 (2007), Supplementary Information, eq. (5)) treat only the balanced case. -/
public theorem_wanted stem_cell_division_model_general_rates
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (lam rPlus rMinus : ℝ) (hRate : 0 < lam) (hPlus : 0 ≤ rPlus) (hMinus : 0 ≤ rMinus)
    (hSum : rPlus + rMinus ≤ 1) (N₀ : ℕ)
    (ξ : ℕ × ℕ → Ω → ℝ × Fin 3)
    (hMeas : ∀ a, Measurable (ξ a))
    (hLaw : ∀ a, HasLaw (ξ a) ((expMeasure lam).prod (divisionLaw rPlus rMinus)) P)
    (hIndep : iIndepFun ξ P) :
    (∀ t, 0 ≤ t → ∀ k : ℕ,
      P.real {ω | stemCount ξ N₀ t ω = k} =
        MathlibExt.Probability.LinearBirthDeath.transitionProb
          (rPlus * lam) (rMinus * lam) t N₀ k) ∧
    (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ k : ℕ,
      P[fun ω => if stemCount ξ N₀ (s + t) ω = k then (1 : ℝ) else 0 |
        countHistory (stemCount ξ N₀) s] =ᵐ[P]
          fun ω => MathlibExt.Probability.LinearBirthDeath.transitionProb
            (rPlus * lam) (rMinus * lam) t (stemCount ξ N₀ s ω) k) ∧
    (∀ n k : ℕ,
      HasDerivWithinAt
        (fun t => MathlibExt.Probability.LinearBirthDeath.transitionProb
          (rPlus * lam) (rMinus * lam) t n k)
        (if k = n + 1 then rPlus * lam * n
         else if n = k + 1 then rMinus * lam * n
         else if k = n then -((rPlus + rMinus) * lam * n) else 0) (Set.Ici 0) 0) ∧
    (∀ t, 0 ≤ t →
      Integrable (fun ω => (stemCount ξ N₀ t ω : ℝ)) P ∧
      (∫ ω, (stemCount ξ N₀ t ω : ℝ) ∂P) =
        (N₀ : ℝ) * Real.exp ((rPlus - rMinus) * lam * t)) ∧
    ((∃ r : ℝ, 0 < r ∧ rPlus = r ∧ rMinus = r) ↔ rPlus = rMinus ∧ 0 < rPlus) ∧
    (∀ r : ℝ, 0 < r → rPlus = r → rMinus = r → ∀ t, 0 ≤ t →
      (∫ ω, (stemCount ξ N₀ t ω : ℝ) ∂P) = (N₀ : ℝ))

end WantedExt.Biology.StemCellDivisionWanted
