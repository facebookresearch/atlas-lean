/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.CrossingPrefixExpectation

/-!
# Crossings among the first segments in a random insertion order
-/

@[expose] public section

open scoped ENNReal
open Cslib.Algorithms.Lean.TimeM (uniformPermutation)

namespace Cslib.Algorithms.Lean.Geometry

open Classical in
/-- **Expected number of crossings among the first `r` segments.** Index a set of `n ≥ 2`
distinct segments by `Fin n`, and let `E` be its unordered crossing pairs, each containing two
distinct labels. The result depends only on these pairs and holds for every such `E`, as in
`expected_prefix_crossing_count`; no geometric realization or independence assumption is needed.

Rearrange `List.finRange n` using `uniformPermutation`, and let `k` count the pairs in `E` whose
labels both occur among the first `r ≤ n` entries. Its extended nonnegative expectation is finite.
If `r < 2`, every prefix contains zero crossing pairs and the expectation is zero. If `2 ≤ r`,
each fixed crossing pair occurs in the prefix with probability
`choose (n - 2) (r - 2) / choose n r`, and the real expectation is both
`E.card * (choose (n - 2) (r - 2) / choose n r)` and
`E.card * (r * (r - 1) / (n * (n - 1)))`.

Source: Bernd Gärtner and Michael Hoffmann, *Computational Geometry*, ETH Zürich,
autumn 2013, Chapter 10, Lemma 10.12:
<https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%2010.pdf>. -/
theorem_wanted expected_prefix_crossings {n r : ℕ} (hn : 2 ≤ n) (hrn : r ≤ n)
    (E : Finset (Sym2 (Fin n))) (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    let dist := uniformPermutation (List.finRange n)
    let k := fun order : List (Fin n) =>
      (E.filter fun e => e.toFinset ⊆ (order.take r).toFinset).card
    let mean := dist.expectENN (fun order => (k order : ℝ≥0∞))
    mean ≠ ⊤ ∧
      (r < 2 → (∀ order : List (Fin n), k order = 0) ∧ mean = 0) ∧
      (2 ≤ r →
        (∀ e ∈ E,
          (dist.toOuterMeasure {order | e.toFinset ⊆ (order.take r).toFinset}).toReal =
            ((n - 2).choose (r - 2) : ℝ) / (n.choose r : ℝ)) ∧
        mean.toReal = (E.card : ℝ) *
          (((n - 2).choose (r - 2) : ℝ) / (n.choose r : ℝ)) ∧
        mean.toReal = (E.card : ℝ) *
          ((r : ℝ) * ((r : ℝ) - 1) / ((n : ℝ) * ((n : ℝ) - 1))))

end Cslib.Algorithms.Lean.Geometry
