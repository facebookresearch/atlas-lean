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
matchings and RNA*, arXiv:2404.18802v4, §2, Lemma 2.4, Corollary 2.6, Theorem 2.8,
Corollaries 2.10 and 2.12, Theorem 2.16 and Corollaries 2.18–2.19.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped Asymptotics Topology

namespace MetaMathlibExt.Endhered

/-- **Joint symmetry, recurrences and limits for endhered patterns.** Among size-$n$ matchings,
for every $n,p,k,m\in\mathbb N$ the number with $k$ decreasing and $m$ increasing occurrences
of length $p$ is unchanged when $k$ and $m$ are exchanged. At length two, $a_{n,k}$ counts
matchings with $k$ stacked pairs: two nested arcs with consecutive starts and consecutive ends
(`21`). For every integer $k$ this also counts matchings with $k$ occurrences of two crossing
arcs with consecutive starts and consecutive ends (`12`).

The initial row is $a_{1,0}=1$ and $a_{1,k}=0$ for $k\ne0$. For $n\ge1$ and $k\in\mathbb Z$,
$a_{n+1,k}=a_{n,k-1}+2(n-k)a_{n,k}+2(k+1)a_{n,k+1}$.
Starting from $a_{2,0}=2$ and $a_{2,1}=1$, the first two columns satisfy, for $n\ge2$,
$a_{n+1,0}=2n a_{n,0}+2(n-1)a_{n-1,0}$ and $a_{n+1,1}=2n(a_{n,1}+a_{n-1,1})$.

As $n\to\infty$, for each fixed $k\in\mathbb N$,
$a_{n,k}\sim (2/e)^{n+1/2}n^n/(2^k k!)$ and $a_{n,k}/a_{n,k+1}\to 2(k+1)$.
For each of `21` and `12`, its occurrence count in a uniformly chosen size-$n$ matching
converges in distribution to a Poisson law of rate $1/2$ (separate marginal limits).

Source: Biane, Hampikian, Kirgizov and Nurligareev, *Endhered patterns in matchings and RNA*,
arXiv:2404.18802v4, §2, Lemma 2.4, Corollary 2.6, Theorem 2.8, Corollaries 2.10 and 2.12,
Theorem 2.16 and Corollaries 2.18–2.19. The empty pattern is counted nowhere here. -/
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
