/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Guy Problem A8a
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.NumberTheory.PrimeGap
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.GuyProblemA8aWanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`GUY-A8a`), CC BY 4.0; also canonicalizes `FC-ErdosProblem4`. Mathlib's prime
enumeration is zero-based, so source gap `dₙ` is represented by `primeGap (n - 1)` for positive
`n`. -/

/-- For every `c > 0`, infinitely many `n > 0` satisfy `primeGap (n - 1) > c * log n * log (log n) *
log (log (log (log n))) / (log (log (log n)))²`. -/
noncomputable def conjecture : Prop :=
  ∀ c : ℝ, 0 < c →
    Set.Infinite { n : ℕ | 0 < n ∧
      (primeGap (n - 1) : ℝ) >
        c * Real.log (n : ℝ) * Real.log (Real.log (n : ℝ)) *
          Real.log (Real.log (Real.log (Real.log (n : ℝ)))) /
          (Real.log (Real.log (Real.log (n : ℝ))) ^ 2) }

-- Carried source audit `UM-00001861-Q001` (see the Moved/ record).

/--
Resolved true: Ford-Green-Konyagin-Tao prove G(X) >= f(X) log X loglog X loglogloglog X /
(logloglog X)^2 with f tending to infinity, where G(X) is the largest prime gap below X. For any
c>0 and large X, take the maximal gap below X, at index n with p_n <= X, so n <= X. Since the
comparison function E is eventually increasing, the gap at n is > c E(X) >= c E(n). This gives
infinitely many n, matching the Lean target. primeGap (n-1) is the source's d_n under the
zero-based Nat.nth indexing, as documented. This records external mathematics; no external Lean
proof was replayed or imported by this migration. Source: K. Ford, B. Green, S. Konyagin, T.
Tao, Large gaps between consecutive prime numbers, Ann. of Math. 183 (2016) 935-974,
arXiv:1408.4505, https://arxiv.org/abs/1408.4505; Erdos Problems #4,
https://www.erdosproblems.com/4. Moved from `OpenConjectures/NumberTheory/GuyProblemA8a`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.NumberTheory.GuyProblemA8aWanted
