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
`F` in every entry. For a sign matrix `F = (-1)^f` it bounds the private-coin randomized
communication complexity of `f` from below (T. Lee and A. Shraibman, "Lower bounds in
communication complexity", *Foundations and Trends in Theoretical Computer Science* 3 (2009),
§4.1, with an additive rather than multiplicative tolerance).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Computability.CommunicationComplexity

/-- **Approximate rank of a sign matrix.** For `F : X → Y → ℝ` and a tolerance `ε`,
`approxRank F ε` is the least rank of a real matrix `M : X → Y → ℝ` with
`|M x y - F x y| ≤ ε` for every `x, y`; the source takes `F` with entries `±1` and
`0 ≤ ε < 1` (T. Lee and A. Shraibman, "Lower bounds in communication complexity",
*Foundations and Trends in Theoretical Computer Science* 3 (2009)). The finiteness hypotheses
on `X` and `Y` are the source's standing matrix setting: `Matrix.rank` needs finite columns.
If no matrix is within `ε` of `F` (for instance when `ε < 0`), the value is `0` by the
convention `sInf ∅ = 0`. -/
noncomputable def approxRank {X Y : Type} [Fintype X] [Fintype Y] (F : X → Y → ℝ)
    (ε : ℝ) : ℕ :=
  sInf {r : ℕ | ∃ M : Matrix X Y ℝ, M.rank = r ∧ ∀ x y, |M x y - F x y| ≤ ε}

end MathlibExt.Computability.CommunicationComplexity
