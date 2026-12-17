/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.LocalFixedPointIteration

/-!
# Local convergence of fixed-point iteration on an open set

The local convergence theorem for fixed-point iteration holds on any open set of real numbers
containing the fixed point, with no bound on the set: a small open interval about the fixed
point lies in the set, and the bounded-interval form applies there.
-/

open Filter Set
open scoped Topology

namespace MathlibExt.Analysis.Numerical.LocalFixedPointIteration

/-- **Local convergence of fixed-point iteration on an open set.** Let `I` be an open set of
real numbers, let `g` be twice continuously differentiable on `I`, and let `p ∈ I` be a fixed
point of `g` with `|deriv g p| < L < 1`. Then there is `δ > 0` with `[p - δ, p + δ] ⊆ I` such
that for every starting point `x` in `[p - δ, p + δ]`, every iterate `g^[k] x` lies in
`[p - δ, p + δ]` and satisfies `|g^[k] x - p| ≤ L ^ k * |x - p|`, and the iterates tend to `p`.
If moreover no iterate equals `p`, the ratio `|g^[k + 1] x - p| / |g^[k] x - p|` tends to
`|deriv g p|`, including zero when the derivative vanishes. The starting point is the zeroth
iterate.

Source: D. Levy, *Introduction to Numerical Analysis*, version of 4 January 2021, §2.2,
Theorem 2.6 and Remarks 1 and 2, <https://www.math.umd.edu/~dlevy/resources/notes.pdf>;
T. A. Driscoll and R. J. Braun, *Fundamentals of Numerical Computation*, §4.2,
Theorem 4.2.1, Corollary 4.2.1 and the remark after it, <https://fncbook.com/fixed-point>.
Both sources state the local version without proof; the bound with a prescribed factor `L`,
the limit of the error ratios and the form on an open set are derived here. -/
public theorem local_fixedPoint_iteration_of_isOpen {I : Set ℝ} {p L : ℝ} {g : ℝ → ℝ}
    (hI : IsOpen I) (hg : ContDiffOn ℝ 2 g I) (hp : p ∈ I) (hfix : g p = p)
    (hL : |deriv g p| < L) (hL₁ : L < 1) :
    ∃ δ > 0, Icc (p - δ) (p + δ) ⊆ I ∧
      ∀ x ∈ Icc (p - δ) (p + δ),
        (∀ k : ℕ, (g^[k]) x ∈ Icc (p - δ) (p + δ) ∧ |(g^[k]) x - p| ≤ L ^ k * |x - p|) ∧
        Tendsto (fun k : ℕ => (g^[k]) x) atTop (𝓝 p) ∧
        ((∀ k : ℕ, (g^[k]) x ≠ p) →
          Tendsto (fun k : ℕ => |(g^[k + 1]) x - p| / |(g^[k]) x - p|)
            atTop (𝓝 |deriv g p|)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hI p hp
  have hsub : Ioo (p - ε) (p + ε) ⊆ I := by
    rw [← Real.ball_eq_Ioo]
    exact hball
  obtain ⟨δ, hδ, hδI, h⟩ := local_fixedPoint_iteration (hg.mono hsub)
    ⟨sub_lt_self p hε, lt_add_of_pos_right p hε⟩ hfix hL hL₁
  exact ⟨δ, hδ, hδI.trans hsub, h⟩

end MathlibExt.Analysis.Numerical.LocalFixedPointIteration
