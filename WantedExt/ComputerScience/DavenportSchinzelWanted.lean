/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Geometry.DavenportSchinzel

public section

namespace Cslib.Algorithms.Lean.Geometry.DavenportSchinzel

/-- **Davenport–Schinzel sequences and their extremal length.** For `1 ≤ n` and `1 ≤ s`,
a finite sequence over the `n`-symbol alphabet `Fin n` is an `(n, s)`-Davenport–Schinzel
sequence exactly when consecutive symbols differ and no ordered pair of distinct symbols
alternates along a subsequence of length `s + 2`. The pattern consists of the first `s + 2`
entries of repeated `[a, b]` pairs; `List.Sublist` permits gaps. Unused alphabet symbols are
allowed. The value `extremalLength n s`, denoted `λₛ(n)`, is attained by such a sequence and
bounds the length of every such sequence.

Sources: D. Halperin and M. Sharir, "Arrangements", Chapter 28 of the *Handbook of Discrete
and Computational Geometry*, 3rd ed., CRC Press, 2017, §28.10,
<https://doi.org/10.1201/9781315119601>; *Computational Geometry*, ETH Zürich lecture notes,
autumn 2013, Chapter 12, Definition 12.1 and the following definition of `λₛ(n)`,
<https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%2012.pdf>. -/
theorem_wanted davenportSchinzel_spec (n s : ℕ) (hn : 1 ≤ n) (hs : 1 ≤ s) :
    (∀ xs : List (Fin n), IsDavenportSchinzel s xs ↔
      xs.IsChain (· ≠ ·) ∧
        ∀ a b : Fin n, a ≠ b →
          ¬ (((List.replicate (s + 2) [a, b]).flatten).take (s + 2)).Sublist xs) ∧
    IsGreatest {k | ∃ xs : List (Fin n), IsDavenportSchinzel s xs ∧ xs.length = k}
      (extremalLength n s)

end Cslib.Algorithms.Lean.Geometry.DavenportSchinzel
