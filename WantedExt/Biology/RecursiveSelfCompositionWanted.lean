/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Dynamics.PeriodicPts.Defs

/-! # Convergence of recursive self-composition of Boolean update rules -/

@[expose] public section

namespace WantedExt.Biology.RecursiveSelfCompositionWanted

/-- For a synchronous Boolean network on `n` nodes, the sequence of iterated update maps
enters a cycle by exponent `2 ^ n`. Here `pStar` is the earliest exponent whose map recurs
at a later exponent, with the zeroth iterate taken to be the identity, and `lStar` is the
least positive period of the recurring logic. Period one gives a steady-state logic;
a larger period gives a cyclic logic. Every attractor has minimal period at most `lStar`.
For every offset after `pStar`, the image is exactly the kernel states: the periodic
points with a strictly positive period, including fixed points.

Source: J. Kim, W. Lee, and K.-H. Cho, "Recursive Self-Composite Approach Towards Structural
Understanding of Boolean Network", IEEE/ACM Transactions on Computational Biology and
Bioinformatics 21(6) (2024), 1775–1783, Theorems 1–3,
https://doi.org/10.1109/tcbb.2024.3415352 (preprint arXiv:2312.17344). -/
public theorem_wanted exists_first_recurring_logic (n : ℕ)
    (f : (Fin n → Bool) → (Fin n → Bool)) :
    ∃ pStar lStar : ℕ,
      pStar ≤ 2 ^ n ∧
      0 < lStar ∧
      (∀ r : ℕ, f^[pStar + r] = f^[pStar + r + lStar]) ∧
      (∀ q : ℕ, q < pStar → ∀ k : ℕ, 0 < k → f^[q] ≠ f^[q + k]) ∧
      (∀ k : ℕ, 0 < k → f^[pStar] = f^[pStar + k] → lStar ≤ k) ∧
      (∀ x : Fin n → Bool, x ∈ Function.periodicPts f →
        Function.minimalPeriod f x ≤ lStar) ∧
      (∀ r : ℕ, Set.range (f^[pStar + r]) = Function.periodicPts f)

end WantedExt.Biology.RecursiveSelfCompositionWanted
