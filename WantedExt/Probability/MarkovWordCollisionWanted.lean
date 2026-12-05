/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Collision bounds for finite Markov words

The entrywise square of a common transition matrix governs the probability
that two independent chains continue to match. This file records the uniform
power estimate used in Arratia and Waterman, *An Erdős–Rényi law with shifts*
(1985), Theorem 3, equation (9).
-/

public section

namespace MathlibExt.Probability.MarkovWordCollision

open scoped Matrix

/-- Let $P$ be row-stochastic on a nonempty finite state space and let $Q$ have
    entries $Q_{ij}=P_{ij}^2$. Suppose $Qv=rv$ for $r>0$ and a vector $v$ with
    every coordinate strictly positive. There are constants $c,C>0$ such that
    $c r^n\le (Q^n\mathbf{1})_i\le C r^n$ for every natural exponent $n$ and
    every state $i$, where $\mathbf{1}$ is the all-ones vector. -/
theorem_wanted squaredTransition_pow_mulVec_one_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (P : Matrix ι ι ℝ) (hP : P ∈ Matrix.rowStochastic ℝ ι)
    (r : ℝ) (hr : 0 < r) (v : ι → ℝ) (hv : ∀ i, 0 < v i)
    (heig : Matrix.of (fun i j => (P i j) ^ 2) *ᵥ v = r • v) :
    let Q : Matrix ι ι ℝ := Matrix.of (fun i j => (P i j) ^ 2)
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n : ℕ) (i : ι),
      c * r ^ n ≤ ((Q ^ n) *ᵥ fun _ => (1 : ℝ)) i ∧
        ((Q ^ n) *ᵥ fun _ => (1 : ℝ)) i ≤ C * r ^ n

end MathlibExt.Probability.MarkovWordCollision
