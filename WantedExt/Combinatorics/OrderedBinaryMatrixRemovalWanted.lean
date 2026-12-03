/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`lean/ComparatorChallenges/MatrixRemoval.lean` (`openai/math`, lines 60–70 at
`3344da59991ed94f9ba711217b29c1d760badfa6`).
No copyright holder or per-file authors are stated in the source or license files.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: OpenAI (project attribution in `lean/formalization.yaml` at the same commit).
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Combinatorics.OrderedBinaryMatrix

/-!
# Failure of polynomial removal for an explicit ordered binary matrix

## References

* OpenAI, *Polynomial removal fails for ordered binary matrices* (September 25, 2026),
  Theorem 1.1, p. 1 (its non-polynomial consequence), and §2.1 (the explicit pattern).
* `openai/math`, `lean/OAI/Combinatorics/MatrixRemoval/Main.lean`, lines 26–34 at
  `3344da59991ed94f9ba711217b29c1d760badfa6`, gives the corresponding Lean result.
-/

namespace OrderedBinaryMatrix

/-- **Failure of polynomial removal for an explicit ordered binary matrix.** For any positive
constants `c` and `C`, there exist `n ≥ 1`, `0 < ε < 1`, and an `n × n` binary matrix at normalized
edit distance at least `ε` from being `removalPattern`-free, yet with strictly fewer than
`c * ε^C * n^132` ordered copies. The two coordinate maps are independently increasing and copies
match zeros as well as ones; normalized distance is the least number of binary cell edits divided
by `n²`. This is the non-polynomial consequence of Theorem 1.1 of
*Polynomial removal fails for ordered binary matrices*. -/
public theorem_wanted no_polynomial_removal_bound (c C : ℝ) (hc : 0 < c) (hC : 0 < C) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∃ A : Matrix (Fin n) (Fin n) Bool,
        ε ≤ (minEdits (by decide) removalPattern A : ℝ) / (n : ℝ) ^ 2 ∧
        ((orderedCopies removalPattern A).card : ℝ) < c * Real.rpow ε C * (n : ℝ) ^ 132

end OrderedBinaryMatrix
