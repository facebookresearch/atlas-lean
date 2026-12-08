/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.DDCFixationChainWanted
public import MathlibExt.Probability.FiniteMarkovChain
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Order.Interval.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace WantedExt.Biology.DDCSubfunctionalizationProbabilityWanted

open WantedExt.Biology.DDCFixationChainWanted
open MeasureTheory
open scoped BigOperators

/-- The real number `(z * μ_r / (μ_c + z * μ_r)) * ∏ j ∈ Finset.range (i - 1),
(z - j - 1) * μ_r / (μ_c + 2 * (z - j - 1) * μ_r)` for natural numbers `z` and `i`
and reals `μ_r` and `μ_c`, where `i - 1` and `z - j - 1` are truncated subtractions
of natural numbers, so that the product is empty for `i ≤ 1`, and a division by zero
gives zero. For `z ≥ 2`, `2 ≤ i ≤ z` and positive rates it is the `P_{S,i}` of the
sources.

Sources: A. Force et al., "Preservation of duplicate genes by complementary,
degenerative mutations", Genetics 151 (1999), 1531–1545,
https://doi.org/10.1093/genetics/151.4.1531; M. Lynch and A. Force, "The probability
of duplicate gene preservation by subfunctionalization", Genetics 154 (2000), 459–473,
https://doi.org/10.1093/genetics/154.1.459. -/
noncomputable def pathProbability (z : ℕ) (μ_r μ_c : ℝ) (i : ℕ) : ℝ :=
  ((z : ℝ) * μ_r / (μ_c + (z : ℝ) * μ_r)) *
    ∏ j ∈ Finset.range (i - 1),
      (((z - j - 1 : ℕ) : ℝ) * μ_r /
        (μ_c + 2 * ((z - j - 1 : ℕ) : ℝ) * μ_r))

/-- The probability that the fixation chain of a duplicate gene pair is resolved by
subfunctionalization: the `P_S` of the sources, the sum of `pathProbability` over the
possible resolution fixations `2 ≤ i ≤ z`.

Sources: A. Force et al., "Preservation of duplicate genes by complementary,
degenerative mutations", Genetics 151 (1999), 1531–1545,
https://doi.org/10.1093/genetics/151.4.1531; M. Lynch and A. Force, "The probability
of duplicate gene preservation by subfunctionalization", Genetics 154 (2000), 459–473,
https://doi.org/10.1093/genetics/154.1.459. -/
noncomputable def totalProbability (z : ℕ) (μ_r μ_c : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 2 z, pathProbability z μ_r μ_c i

/-- The event that the fixation chain is first resolved, by subfunctionalization, at
the `i`-th fixation: the decoded states before `i` are unresolved and the decoded
state at `i` is subfunctionalized. -/
def resolvedBySubAt (z M : ℕ) (encode : State z ≃ Fin (M + 1)) (i : ℕ) :
    Set (ℕ → Fin (M + 1)) :=
  {ω | (∀ k < i, ¬Resolved (encode.symm (ω k))) ∧
    Subfunctionalized (encode.symm (ω i))}

/-- The event that the fixation chain is resolved by subfunctionalization: some decoded
state is subfunctionalized. -/
def resolvedBySub (z M : ℕ) (encode : State z ≃ Fin (M + 1)) :
    Set (ℕ → Fin (M + 1)) :=
  {ω | ∃ n, Subfunctionalized (encode.symm (ω n))}

/-- The event that the fixation chain is resolved by nonfunctionalization: some decoded
state is nonfunctionalized. -/
def resolvedByNon (z M : ℕ) (encode : State z ≃ Fin (M + 1)) :
    Set (ℕ → Fin (M + 1)) :=
  {ω | ∃ n, Nonfunctionalized (encode.symm (ω n))}

/-- The probability of duplicate-gene preservation by subfunctionalization. Let `z ≥ 2`,
`μ_r > 0` and `μ_c > 0`, and let `X` be the fixation chain of the DDC model with `z`
subfunctions and rates `μ_r` and `μ_c`, realized as the coordinate process on discrete
path space with the transition probabilities of `transitionProbability`. For
`2 ≤ i ≤ z`, the probability that `X` is resolved by subfunctionalization at the `i`-th
fixation, after `i - 1` consecutive losses of subfunctions by one copy followed by one
loss by the other copy, is `pathProbability z μ_r μ_c i`. The probability that `X` is
resolved by subfunctionalization is `totalProbability z μ_r μ_c`, and the probability
that it is resolved by nonfunctionalization is `1` minus that. In particular, for
`z = 2` the subfunctionalization probability is `2 * (μ_r / (μ_c + 2 * μ_r)) ^ 2`.

Sources: A. Force, M. Lynch, F. B. Pickett, A. Amores, Y.-L. Yan and J. Postlethwait,
"Preservation of duplicate genes by complementary, degenerative mutations", Genetics
151 (1999), 1531–1545, https://doi.org/10.1093/genetics/151.4.1531: "The probability
of subfunctionalization", pp. 1534–1535, (1)–(4). M. Lynch and A. Force, "The
probability of duplicate gene preservation by subfunctionalization", Genetics 154
(2000), 459–473, https://doi.org/10.1093/genetics/154.1.459: p. 462 (`P_n` and `P_s`);
"Two subfunctions", (2), p. 463, and (3), p. 464; "Additional subfunctions", (4)–(6),
pp. 464–466, and Figure 6, p. 466. -/
public theorem_wanted subfunctionalization_probability
    (z : ℕ) (hz : 2 ≤ z) (μ_r μ_c : ℝ) (hμ_r : 0 < μ_r) (hμ_c : 0 < μ_c)
    (M : ℕ) (encode : State z ≃ Fin (M + 1)) (P : StochasticMatrix M)
    (μ : Measure (ℕ → Fin (M + 1)))
    (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Fin (M + 1))))
    (hprob : IsProbabilityMeasure μ)
    (hchain : MathlibExt.Probability.FiniteMarkovChain.IsFiniteMarkovChain
      (fun n ω => ω n) P ℱ μ)
    (hinit : ∀ᵐ ω ∂μ, ω 0 = encode (initialState z))
    (htotal : ∀ s : State z, ¬Resolved s → 0 < totalRate μ_r μ_c s)
    (hperm : ∀ (s : State z) (e : Mutation z), Permitted s e →
      ∀ j, (mutationResult s e j).Nonempty)
    (htrans : ∀ s t : State z,
      P.prob (encode s) (encode t) = transitionProbability μ_r μ_c s t) :
    (∀ i : ℕ, 2 ≤ i → i ≤ z →
      (μ (resolvedBySubAt z M encode i)).toReal = pathProbability z μ_r μ_c i) ∧
    (μ (resolvedBySub z M encode)).toReal = totalProbability z μ_r μ_c ∧
    (μ (resolvedByNon z M encode)).toReal = 1 - totalProbability z μ_r μ_c ∧
    (z = 2 → totalProbability z μ_r μ_c = 2 * (μ_r / (μ_c + 2 * μ_r)) ^ 2)

end WantedExt.Biology.DDCSubfunctionalizationProbabilityWanted
