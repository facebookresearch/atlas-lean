/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Approximate rank of a sign matrix

The `ε`-approximate rank of a real matrix `F` is the least rank of a real matrix within `ε` of
`F` in every entry. For a sign matrix `F = (-1)^f`, its logarithm bounds the private-coin
randomized communication complexity of `f` from below: a private-coin protocol of error `ε`
and cost `c` gives `rank_{2ε}(F) ≤ 2^c` (T. Lee and A. Shraibman, "Lower bounds in
communication complexity", *Foundations and Trends in Theoretical Computer Science* 3 (2009),
Theorem 4.3 (Krause), stated there with the multiplicative approximate rank of Definition 4.1
at `α = 1 / (1 - 2ε)`).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Computability.CommunicationComplexity

/-- **Approximate rank of a real matrix.** For finite `X` and `Y`, a real matrix
`F : X → Y → ℝ` and a real tolerance `ε`, `approxRank F ε` is the least rank of a real matrix
`M : X → Y → ℝ` with `|M x y - F x y| ≤ ε` for every `x, y`. If no matrix is within `ε` of
`F` (for instance when `ε < 0`), the value is `0` by the convention `sInf ∅ = 0`. T. Lee and
A. Shraibman ("Lower bounds in communication complexity", *Foundations and Trends in
Theoretical Computer Science* 3 (2009), Definition 4.1) define approximate rank
multiplicatively: for a sign matrix `A` and `α ≥ 1`, the least rank of a real matrix `B` with
`1 ≤ A x y * B x y ≤ α` for every `x, y`. For a sign matrix and `0 ≤ ε < 1`, dividing an
approximant by `1 - ε` turns the additive condition into this one with
`α = (1 + ε) / (1 - ε)`, without changing rank. -/
noncomputable def approxRank {X Y : Type} [Fintype X] [Fintype Y] (F : X → Y → ℝ)
    (ε : ℝ) : ℕ :=
  sInf {r : ℕ | ∃ M : Matrix X Y ℝ, M.rank = r ∧ ∀ x y, |M x y - F x y| ≤ ε}

end MathlibExt.Computability.CommunicationComplexity
