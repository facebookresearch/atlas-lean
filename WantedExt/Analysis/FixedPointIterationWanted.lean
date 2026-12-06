/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Logic.Function.Iterate

@[expose] public section

namespace MetaMathlibExt

open Set Filter Topology

/-- **Local convergence of fixed-point iteration.** Let `I` be an open real interval,
let `g` have two continuous derivatives on `I`, and let `p ∈ I` satisfy `g p = p` and
`|deriv g p| < 1`. Every prescribed `L` with `|deriv g p| < L < 1` admits a radius
`δ > 0` with `[p - δ, p + δ] ⊆ I` such that iterates from any point of that closed
interval stay there, satisfy a geometric error bound, and converge to `p`.
If no iterate equals `p`, successive absolute-error ratios tend to `|deriv g p|`.
Thus a nonzero derivative gives linear convergence with rate `|deriv g p| ∈ (0, 1)`,
and a zero derivative gives error ratios tending to zero, under the same non-hitting condition.

The ambient function `g : ℝ → ℝ` is constrained only on `I`. The iterate `g^[n] x₁`
represents `x_{n+1}` in the one-based sequence, so the geometric exponent is `n`.

Sources: T. A. Driscoll and R. J. Braun, *Fundamentals of Numerical Computation*,
online edition, Section 4.2, Definitions 4.2.2–4.2.3, error expansions (4.2.2)–(4.2.3),
Observation 4.2.1, Theorem 4.2.1 and Corollary 4.2.1, https://fncbook.com/fixed-point;
D. Levy, *Introduction to Numerical Analysis*, lecture notes, University of Maryland,
4 January 2021, Section 2.2, Theorem 2.6 and Remarks 1–2,
https://www.math.umd.edu/~dlevy/resources/notes.pdf. -/
theorem_wanted fixed_point_iteration_local_convergence
    {I : Set ℝ} {g : ℝ → ℝ} {p : ℝ}
    (hIopen : IsOpen I) (hIinterval : OrdConnected I)
    (hg : ContDiffOn ℝ 2 g I) (hp : p ∈ I) (hfixed : g p = p)
    (hderiv : |deriv g p| < 1) :
    ∀ (L : ℝ), |deriv g p| < L → L < 1 →
      ∃ δ : ℝ, 0 < δ ∧ Icc (p - δ) (p + δ) ⊆ I ∧
        ∀ x₁ ∈ Icc (p - δ) (p + δ),
          (∀ n : ℕ, g^[n] x₁ ∈ Icc (p - δ) (p + δ)) ∧
          (∀ n : ℕ, |g^[n] x₁ - p| ≤ L ^ n * |x₁ - p|) ∧
          Tendsto (fun n : ℕ => g^[n] x₁) atTop (𝓝 p) ∧
          ((∀ n : ℕ, g^[n] x₁ ≠ p) →
            Tendsto (fun n : ℕ => |g^[n + 1] x₁ - p| / |g^[n] x₁ - p|)
              atTop (𝓝 |deriv g p|))

end MetaMathlibExt
