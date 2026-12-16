/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.StemCellDivision
public import MathlibExt.Probability.BranchingProcess.LinearBirthDeath
public import MathlibExt.Probability.BranchingProcess.LinearBirthDeathTransition
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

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

/-- Clayton–Klein–Simons stem-cell division model: construction and the critical case. Each cell has
an exponential rate-`λ` lifetime independent of its outcome and all other cells: two stem daughters
with probability `rPlus`, one stem and one committed daughter with probability
$1-\mathit{rPlus}-\mathit{rMinus}$, or two committed daughters with probability `rMinus`. The
generation construction gives the stem count, including asymmetric divisions that leave its value
unchanged; the count starts at `N₀`, zero is absorbing, and each count is measurable. Under
homeostatic balance $\mathit{rPlus} = \mathit{rMinus} = r > 0$ the stem count is the critical linear
birth–death process with birth and death rates $r \cdot \lambda \cdot n$: its law at each time is
that process's transition law from `N₀`, and given its history up to time `s`, its law at time
$s + t$ is the transition law from its value at `s`.

Sources: A. M. Klein and B. D. Simons, "Universal patterns of stem cell fate in cycling adult
tissues", Development 138(15) (2011), 3103–3111, Box 2 ("Cell-autonomous self-renewal"),
https://doi.org/10.1242/dev.060103, for the balanced case as a critical birth–death process;
E. Clayton et al., "A single type of progenitor cell maintains normal epidermis", Nature 446 (2007),
185–189, Supplementary Information, eq. (5), https://doi.org/10.1038/nature05574, for the division
model with fate probabilities $r$, $1-2r$ and $r$. Unequal fate probabilities, and the truncation,
starting-value, absorption and measurability clauses, are this formalization's. -/
public theorem_wanted stem_cell_division_model
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (lam rPlus rMinus : ℝ) (hRate : 0 < lam) (hPlus : 0 ≤ rPlus) (hMinus : 0 ≤ rMinus)
    (hSum : rPlus + rMinus ≤ 1) (N₀ : ℕ)
    (ξ : ℕ × ℕ → Ω → ℝ × Fin 3)
    (hMeas : ∀ a, Measurable (ξ a))
    (hLaw : ∀ a, HasLaw (ξ a) ((expMeasure lam).prod (divisionLaw rPlus rMinus)) P)
    (hIndep : iIndepFun ξ P) :
    (∀ i t, 0 ≤ t → ∀ᵐ ω ∂P,
      ∃ d₀ : ℕ, ∀ d ≥ d₀, truncatedCount ξ d i 0 t ω = lineageCount ξ i t ω) ∧
    (∀ᵐ ω ∂P, stemCount ξ N₀ 0 ω = N₀ ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → stemCount ξ N₀ s ω = 0 → stemCount ξ N₀ t ω = 0) ∧
    (∀ t, 0 ≤ t → Measurable (stemCount ξ N₀ t)) ∧
    (∀ r : ℝ, 0 < r → rPlus = r → rMinus = r →
      (∀ t, 0 ≤ t → ∀ k : ℕ,
        P.real {ω | stemCount ξ N₀ t ω = k} =
          MathlibExt.Probability.LinearBirthDeath.transitionProb (r * lam) (r * lam) t N₀ k) ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ k : ℕ,
        P[fun ω => if stemCount ξ N₀ (s + t) ω = k then (1 : ℝ) else 0 |
          countHistory (stemCount ξ N₀) s] =ᵐ[P]
            fun ω => MathlibExt.Probability.LinearBirthDeath.transitionProb
              (r * lam) (r * lam) t (stemCount ξ N₀ s ω) k))

end WantedExt.Biology.StemCellDivisionWanted
