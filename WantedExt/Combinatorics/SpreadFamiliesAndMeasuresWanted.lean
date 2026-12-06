/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.SetFamily.RelativeSpread
public import MathlibExt.Combinatorics.SetFamily.ImprovedBoundsSunflowerLemma

namespace SetFamily

open scoped Classical in
/-- **Spread families and spread measures.** On a finite ground type `X`, a multiset family
`F` is `κ`-spread, for real `κ > 1`, precisely when every test subset `S` is contained in at
most `κ ^ (-|S|) * |F|` occurrences. A probability measure `ν` on subsets of `X` is `κ`-spread
precisely when every upper event has mass at most `κ ^ (-|S|)`. A family is `ℓ`-bounded
precisely when each member has cardinality at most `ℓ`; the set-system predicate is applied
to the underlying family of subsets, since multiplicity does not affect boundedness.

The test subsets include the empty set. No nonemptiness assumption is imposed: both the
empty multiset and the singleton multiset containing the empty set are spread. Nonemptiness
of the family, and of its members for disjoint-member conclusions, belongs to subsequent
existence results rather than these definitions.

Sources: R. Alweiss, S. Lovett, K. Wu and J. Zhang, *Improved bounds for the sunflower lemma*,
Annals of Mathematics 194(3) (2021), arXiv:1908.08483; K. Frankston, J. Kahn, B. Narayanan and
J. Park, *Thresholds versus fractional expectation-thresholds*, Annals of Mathematics 194(2)
(2021), arXiv:1910.13433, display (4) and the following paragraph. -/
public theorem_wanted spread_families_and_measures (X : Type*) [Fintype X]
    (F : Multiset (Finset X)) (ν : MeasureTheory.ProbabilityMeasure (Finset X))
    (κ : Set.Ioi (1 : ℝ)) (ℓ : ℕ) :
    (IsRelSpread F κ ↔ ∀ S : Finset X,
      (F.countP (S ⊆ ·) : ℝ) ≤ κ.val ^ (-(S.card : ℤ)) * F.card) ∧
    (IsRelSpreadMeasure ν κ ↔ ∀ S : Finset X,
      (ν {T | S ⊆ T} : ℝ) ≤ κ.val ^ (-(S.card : ℤ))) ∧
    (MathlibExt.Combinatorics.ImprovedBoundsSunflowerLemmaWanted.Set.IsSystem ℓ
      {A : Set X | ∃ B ∈ F, (B : Set X) = A} ↔ ∀ A ∈ F, A.card ≤ ℓ)

end SetFamily
