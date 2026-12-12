/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.MachineLearning.PACLearning.Natarajan
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Set.Card

/-! # Natarajan's lemma

The binomial-sum upper bound for multiclass labelings, with its polynomial and
binary refinements.
-/

@[expose] public section

namespace Cslib.MachineLearning.PACLearning

open scoped BigOperators

/-- **Natarajan's lemma.** A concept class of Natarajan dimension at most `d`,
over a finite label type of cardinality `k`, realizes at most
`∑ i ∈ Finset.range (d + 1), n.choose i * (k.choose 2) ^ i` distinct
evaluation vectors on `n` sample points. The domain and class may be infinite,
and sample points may repeat. Taking `α = Fin n` and `x = id` gives the bound
for any set of labelings of `n` points.

For `1 ≤ k`, the sum is at most
`(∑ i ∈ Finset.range (d + 1), n.choose i) * k ^ (2 * d)`,
which is at most `(n + 1) ^ d * k ^ (2 * d)`. For `k = 2`, the sum
is the Sauer–Shelah sum. Empty samples, empty classes and `d = 0` are allowed.

Sources: B. K. Natarajan, "On Learning Sets and Functions",
*Machine Learning* 4 (1989), 67–97; S. Shalev-Shwartz and S. Ben-David,
*Understanding Machine Learning: From Theory to Algorithms*,
Cambridge University Press, 2014, Chapter 29. -/
theorem_wanted natarajan_lemma_sum {α β : Type*} [Fintype β]
    (C : ConceptClass α β) (d : ℕ) (hd : NDimLE C d)
    (n : ℕ) (x : Fin n → α) :
    let k := Fintype.card β
    let r := ((fun c : α → β => fun i : Fin n => c (x i)) '' C).ncard
    let B := ∑ i ∈ Finset.range (d + 1), n.choose i * (k.choose 2) ^ i
    let S := ∑ i ∈ Finset.range (d + 1), n.choose i
    r ≤ B ∧
      (1 ≤ k → B ≤ S * k ^ (2 * d) ∧
        S * k ^ (2 * d) ≤ (n + 1) ^ d * k ^ (2 * d)) ∧
      (k = 2 → B = S ∧ r ≤ S)

end Cslib.MachineLearning.PACLearning
