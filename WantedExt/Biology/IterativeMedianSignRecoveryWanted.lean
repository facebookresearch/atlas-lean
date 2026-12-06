/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.ReferenceBasedDifferentialAbundance
public import Mathlib.Basic.Sign.Defs
public import MathlibExt.Probability.Statistics.MidpointMedian
import Batteries.Util.ProofWanted

/-!
# Iterative median-sign recovery of differential components

This is the noiseless procedure of Shulei Wang, “Robust differential abundance test in
compositional data”, *Biometrika* 110 (2023), 169–185, doi:10.1093/biomet/asac029;
preprint arXiv:2101.08765, §3.1, Theorem 1. The inputs are two known compositions, not
sample estimates. The empirical test and its family-wise error bound are separate results.
-/

@[expose] public section

namespace WantedExt.Biology.IterativeMedianSignRecovery

open Domains.Biology.Omics.ReferenceBasedDifferentialAbundance

variable {K : Type*} {d : ℕ}

/-- Difference between the two proportions at `i` after renormalizing each composition on `V`.
The procedure uses this only for `i ∈ V`. On its trajectory both sums are positive: `V` contains
the nonempty reference class, on which both compositions are positive. -/
def renormalizedDifference [Field K] (Q₁ Q₂ : Fin d → K) (V : Finset (Fin d)) (i : Fin d) : K :=
  Q₁ i / (∑ j ∈ V, Q₁ j) - Q₂ i / (∑ j ∈ V, Q₂ j)

/-- Median of the renormalized differences on `V`, counting one observation per component.
For even size use the mean of the two middle values; the same expression gives the middle
value for odd size. The default `0` for the empty set is never used in the recovery theorem. -/
def differenceMedian [Field K] [LinearOrder K] [IsStrictOrderedRing K] (Q₁ Q₂ : Fin d → K)
    (V : Finset (Fin d)) : K :=
  let xs := (V.val.map (renormalizedDifference Q₁ Q₂ V)).sort (· ≤ ·)
  (xs[(V.card - 1) / 2]?.getD 0 + xs[V.card / 2]?.getD 0) / 2

/-- On real inputs the median used in each round is the midpoint median of the multiset of
renormalized differences, including when `V` is empty or contains tied observations. -/
theorem differenceMedian_eq_midpointMedian (Q₁ Q₂ : Fin d → ℝ) (V : Finset (Fin d)) :
    differenceMedian Q₁ Q₂ V = (V.val.map (renormalizedDifference Q₁ Q₂ V)).midpointMedian := by
  simp only [differenceMedian, Multiset.midpointMedian_eq_sorted, Multiset.length_sort,
    Multiset.card_map, Finset.card_val]

/-- Components of `V` whose difference has a sign other than the median's sign. Zero is a
separate sign: a nonzero median discards zeros, and a zero median discards every nonzero. -/
def discarded [Field K] [LinearOrder K] [IsStrictOrderedRing K] (Q₁ Q₂ : Fin d → K)
    (V : Finset (Fin d)) : Finset (Fin d) :=
  let m := differenceMedian Q₁ Q₂ V
  V.filter fun i ↦ SignType.sign (renormalizedDifference Q₁ Q₂ V i) ≠ SignType.sign m

/-- `(U, V)` after `t` updates: `U` accumulates discarded components and `V` holds the survivors.
An empty discard set leaves both sets unchanged, so the sequence stays at its stopping state. -/
def recoveryState [Field K] [LinearOrder K] [IsStrictOrderedRing K] (Q₁ Q₂ : Fin d → K) :
    ℕ → Finset (Fin d) × Finset (Fin d)
  | 0 => (∅, Finset.univ)
  | t + 1 =>
    let (U, V) := recoveryState Q₁ Q₂ t
    let W := discarded Q₁ Q₂ V
    (U ∪ W, V \ W)

/-- **Noiseless median-sign recovery** (Wang, arXiv:2101.08765, §3.1, Theorem 1;
proof in §6.8). Take two nonnegative compositions with positive combined mass at each component.
Let `I₀` be a reference set of maximum cardinality and a strict majority of all components;
`I₁` is its complement. At the first empty discard, the survivors are exactly `I₀` and the
accumulated discards exactly `I₁`. Counting that last check, there are at most `I₁.card + 1`
iterations: `t` counts the preceding nonempty updates, so the final check is number `t + 1`. -/
theorem_wanted noiselessMedianSignRecovery (Q₁ Q₂ : Fin d → ℝ) (I₀ : Finset (Fin d))
    (h₁ : ∀ i, 0 ≤ Q₁ i) (h₂ : ∀ i, 0 ≤ Q₂ i) (hs₁ : ∑ i, Q₁ i = 1) (hs₂ : ∑ i, Q₂ i = 1)
    (hpos : ∀ i, 0 < Q₁ i + Q₂ i) (href : IsReferenceSet Q₁ Q₂ I₀)
    (hmax : ∀ J, IsReferenceSet Q₁ Q₂ J → J.card ≤ I₀.card) (hmajority : d < 2 * I₀.card) :
    let I₁ := Finset.univ \ I₀
    ∃ t : ℕ, (∀ s < t, (discarded Q₁ Q₂ (recoveryState Q₁ Q₂ s).2).Nonempty) ∧
      discarded Q₁ Q₂ (recoveryState Q₁ Q₂ t).2 = ∅ ∧ t + 1 ≤ I₁.card + 1 ∧
      (recoveryState Q₁ Q₂ t).2 = I₀ ∧ (recoveryState Q₁ Q₂ t).1 = I₁

end WantedExt.Biology.IterativeMedianSignRecovery
