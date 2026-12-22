/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Coalescent.InfinitelyManySitesHistory

/-!
# Optimal importance sampling for the infinitely-many-sites Λ-coalescent

The statements below concern the exact construction (Birkner, Blath and Steinrücken 2011,
§2.1–2.2 and Appendix A.1). They use the countable mass functions of
`Domains.Biology.PopulationGenetics.Coalescent.InfinitelyManySitesHistory`, not arbitrary
likelihoods or transition matrices. Practical approximations from §2.3 are separate:
Griffiths–Tavaré normalizes backward recursion coefficients, Stephens–Donnelly chooses among
eligible lineages and truncates its merger-size weights by type multiplicity, and the
compressed-genetree methods use separate one- and two-site marginal calculations.
Unbiasedness under support and the constant optimal weight are proved in the model module.

Source: M. Birkner, J. Blath and M. Steinrücken, *Importance sampling for Lambda-coalescents
in the infinitely many sites model*, Theor. Popul. Biol. 79 (2011), 155–173,
[arXiv:1105.1836](https://arxiv.org/abs/1105.1836).
-/

@[expose] public section

open MeasureTheory unitInterval
open scoped ENNReal NNReal

namespace MathlibExt.Biology.PopulationGenetics.Coalescent.InfinitelyManySites

open LambdaCoalescent

variable {Λ : Measure I} [IsFiniteMeasure Λ] {r : ℝ≥0}

/-- The forward histories of target size `n ≥ 1` have total probability one for a nonzero
finite `Λ` and a nonnegative finite mutation rate. Histories include the stop probability
and list the root first. See Birkner–Blath–Steinrücken (2011), §2.1, equation (2.2), and
Appendix A.1. -/
theorem_wanted forwardHistoryMass_tsum_eq_one (hΛ : Λ ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ∑' h : List Genetree, forwardHistoryMass Λ r n h = 1

/-- **The block-counting Green function** for a nonzero finite `Λ` is finite at transient
counts. Its diagonal `g(m,m)` for `m ≥ 2` is the reciprocal of the total merger rate, the
mean time spent at the initial count before the first jump. See Birkner–Blath–Steinrücken
(2011), Appendix A.1, equations (A.2) and (A.4). -/
theorem_wanted blockGreen_finite_and_diagonal (hΛ : Λ ≠ 0) {n m : ℕ} (hm : 2 ≤ m)
    (hmn : m ≤ n) :
    blockGreen Λ n m < ⊤ ∧
      blockGreen Λ m m = (ENNReal.ofReal (totalMergerRate Λ m))⁻¹

/-- **Sampling probability and history Green function** (Birkner–Blath–Steinrücken 2011,
Lemma 2.1, equations (2.11)–(2.13)). For a configuration of size `b ≥ 2`, `p(x)` is its own
size-`b` visit probability times the probability that sampling stops at the next event.
For a larger target size `n`, `G⁽ⁿ⁾(x) = p(x) g(n,b) (br + q_b)`. This multiplicative identity
also handles skipped counts (both sides are zero). The probability `p(x)` can be recovered
by division only when `g(n,b) > 0`. The size-one root has its own initial/stop convention;
`g(n,1)` is not part of this formula. -/
theorem_wanted samplingMass_eq_visitMass (hΛ : Λ ≠ 0) (x : Genetree)
    (hx : 2 ≤ sampleSize x) :
    samplingMass Λ r x = visitMass Λ r (sampleSize x) x * stopMass Λ r (sampleSize x) x ∧
      ∀ n > sampleSize x,
        visitMass Λ r n x = samplingMass Λ r x * (blockGreen Λ n (sampleSize x) *
          eventRate Λ r (sampleSize x)) ∧
        (0 < blockGreen Λ n (sampleSize x) →
          samplingMass Λ r x = visitMass Λ r n x /
            (blockGreen Λ n (sampleSize x) * eventRate Λ r (sampleSize x)))

/-- **The optimal proposal is the reversed Markov chain** (Birkner–Blath–Steinrücken 2011,
Lemma 2.2 and equation (2.14)). For a positive-probability observed sample `x`, the normalized
conditional law on reversed histories has the path probabilities of a chain started at `x`
and stopped on its first visit to `root`. Its transitions are `backwardStep`, the forward
probabilities multiplied by the ratio of predecessor to current visit probabilities off the
root. The rows at reachable configurations are normalized, and `root` is absorbing if the
chain is continued there. No conditional probabilities are asserted off the support. -/
theorem_wanted optimalHistoryMass_eq_backwardChain (hΛ : Λ ≠ 0) {x : Genetree}
    (hx : 0 < samplingMass Λ r x) :
    (∑' h : List Genetree, optimalHistoryMass Λ r x h) = 1 ∧
    (∀ z, 0 < visitMass Λ r (sampleSize x) z →
      (∑' y, backwardStep Λ r (sampleSize x) z y) = 1) ∧
    ∀ h : List Genetree, optimalHistoryMass Λ r x h =
      if h.head? = some x ∧ h.getLast? = some root ∧ root ∉ h.dropLast then
        pathProduct (backwardStep Λ r (sampleSize x)) h
      else 0

/-- **The optimal backward transition is independent of the target sample size**
(Birkner–Blath–Steinrücken 2011, Lemma 2.2 and Remark 2.3). A configuration `x` visited with
positive probability in the size-`n` history has the same backward row as in the history
with target size exactly `sampleSize x`. This gives equality between any two target sizes
on their common support. A size-`n` history can skip intermediate counts, where the formula
using its visit probabilities would divide by zero; this statement does not assign a
conditional law there. -/
theorem_wanted backwardStep_eq_at_own_size (hΛ : Λ ≠ 0) {n : ℕ} (x y : Genetree)
    (hx : 0 < visitMass Λ r n x) :
    backwardStep Λ r n x y = backwardStep Λ r (sampleSize x) x y

end MathlibExt.Biology.PopulationGenetics.Coalescent.InfinitelyManySites
