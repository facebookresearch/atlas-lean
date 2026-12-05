/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.UniformOn
public import MathlibExt.Combinatorics.Enumerative.EndheredPatterns

/-!
# Symmetry, enumeration and Poisson limits for endhered patterns

Source: C. Biane, G. Hampikian, S. Kirgizov and K. Nurligareev, *Endhered patterns in
matchings and RNA*, §2, Corollary 2.6, Theorem 2.8, Corollaries 2.10 and 2.12,
Theorem 2.16 and Corollaries 2.18–2.19.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Asymptotics Topology

namespace MetaMathlibExt.Endhered

/-- Increasing and decreasing endhered patterns of length `p` have a symmetric joint
distribution. At length two, let `a n k` count matchings with `k` nested pairs (`21`);
it also counts matchings with `k` crossing pairs (`12`). The three-term recurrence below
holds for every integer `k`, with initial row supported at zero. The zero and one columns
also satisfy the indicated second-order recurrences. For each fixed natural `k`, the exact
leading term is `(2/e)^(n+1/2) * n^n / (2^k * k!)`, and the ratio of column `k` to the next
tends to `2*(k+1)`. For either pattern, its count in a uniform matching converges in law to
Poisson with rate `1/2`. These are marginal limits, not a claim of independence. -/
theorem_wanted endheredPatternStatistics :
    (∀ n p k m : ℕ,
      jointCount n (Fin.revPerm (n := p)) (Equiv.refl _) k m =
        jointCount n Fin.revPerm (Equiv.refl (Fin p)) m k) ∧
    (∀ (n : ℕ) (k : ℤ), count n (Fin.revPerm (n := 2)) k = count n (Equiv.refl (Fin 2)) k) ∧
    (let a := fun n k ↦ (count n (Fin.revPerm (n := 2)) k : ℤ)
     (∀ k : ℤ, a 1 k = if k = 0 then 1 else 0) ∧
     (∀ (n : ℕ), 1 ≤ n → ∀ k : ℤ,
       a (n + 1) k = a n (k - 1) + 2 * ((n : ℤ) - k) * a n k + 2 * (k + 1) * a n (k + 1)) ∧
     a 2 0 = 2 ∧ a 2 1 = 1 ∧
     (∀ (n : ℕ), 2 ≤ n → a (n + 1) 0 = 2 * n * a n 0 + 2 * ((n : ℤ) - 1) * a (n - 1) 0) ∧
     (∀ (n : ℕ), 2 ≤ n → a (n + 1) 1 = 2 * n * (a n 1 + a (n - 1) 1))) ∧
    (∀ k : ℕ,
      ((fun n : ℕ ↦ (count n (Fin.revPerm (n := 2)) k : ℝ)) ~[atTop]
        (fun n : ℕ ↦ 1 / ((2 : ℝ) ^ k * k.factorial) *
          (2 / Real.exp 1) ^ ((n : ℝ) + 1 / 2) * (n : ℝ) ^ n)) ∧
      Tendsto (fun n : ℕ ↦ (count n (Fin.revPerm (n := 2)) k : ℝ) /
        count n (Fin.revPerm (n := 2)) ((k : ℤ) + 1)) atTop (𝓝 (2 * ((k : ℝ) + 1)))) ∧
    (∀ π : Equiv.Perm (Fin 2), π = Fin.revPerm ∨ π = Equiv.refl _ →
      TendstoInDistribution (fun n (M : Matching n) ↦ occurrences M π) atTop id
        (fun n ↦ uniformOn (Set.univ : Set (Matching n))) (poissonMeasure (1 / 2)))

end MetaMathlibExt.Endhered
