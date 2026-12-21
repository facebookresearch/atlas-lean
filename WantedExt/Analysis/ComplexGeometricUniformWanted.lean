/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

@[expose] public section

open Filter Metric

namespace MathlibExt.Analysis.ComplexGeometricUniformWanted

/-- **Uniform convergence of the complex geometric series on closed subdiscs.**
Fix a real `ρ` with `0 ≤ ρ < 1`. The polynomials `S n z = ∑ j ∈ Finset.range (n + 1), z ^ j`
converge uniformly to `1 / (1 - z)` on the closed disc `‖z‖ ≤ ρ`; explicitly, for every `ε > 0`
there is `N` such that `‖S n z - 1 / (1 - z)‖ < ε` for all `n ≥ N` and all `z` with `‖z‖ ≤ ρ`.
The bound `0 ≤ ρ` is the page's; the statement does not use it (the disc is empty for `ρ < 0`),
so it is the unused hypothesis `_hρ₀`.

Source: G. Cain, *Complex Analysis*, online text, copyright 1999, 2001,
https://cain.math.gatech.edu/winter99/ch8.pdf, Chapter 8, §8.3, pp. 8.5–8.6 (the geometric
series converges uniformly to `1 / (1 - z)` for `|z| ≤ ρ < 1`), with uniform convergence as
defined in §8.1, p. 8.1. -/
public theorem_wanted tendstoUniformlyOn_geometric_closedBall {ρ : ℝ} (_hρ₀ : 0 ≤ ρ)
    (hρ : ρ < 1) :
    TendstoUniformlyOn (fun n (z : ℂ) => ∑ j ∈ Finset.range (n + 1), z ^ j)
        (fun z => 1 / (1 - z)) atTop (closedBall 0 ρ) ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ z : ℂ, ‖z‖ ≤ ρ →
        ‖(∑ j ∈ Finset.range (n + 1), z ^ j) - 1 / (1 - z)‖ < ε

end MathlibExt.Analysis.ComplexGeometricUniformWanted
