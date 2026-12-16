/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi

/-!
# Grid norms, grid regularity and normalized products of matrices

Uniform averages of nonnegative matrices on finite index types, as used by Kelley, Lovett and
Meka: the mean (density), the `(k,ℓ)`-grid average and grid norm, grid-regular and
left-lower-bounded matrices, the normalized product of two matrices over a common middle
index, and the moment (`Lᵏ`) norm.

## References

* Z. Kelley, S. Lovett and R. Meka, "Explicit separations between randomized and
  deterministic Number-on-Forehead communication", ECCC TR23-124 (2023), arXiv:2308.12451.
-/

@[expose] public section

namespace Cslib.Complexity.GridRegularity

open scoped BigOperators

/-- **Mean (density) of a nonnegative matrix.** For `A : X → Y → NNReal` on
finite types, the mean `𝔼[A]` is the sum of all entries divided by
`|X| * |Y|`. On nonempty finite `X`, `Y` this is the expectation of `A` under
the uniform distribution; on empty types it is the junk value `0`. -/
noncomputable def mean {X Y : Type*} [Fintype X] [Fintype Y]
    (A : X → Y → NNReal) : ℝ :=
  (∑ x, ∑ y, (A x y : ℝ)) / (Fintype.card X * Fintype.card Y : ℝ)

/-- **Density of a Boolean matrix.** For a Boolean matrix `B` on finite index
types, the density `δ = 𝔼[B]` is the `mean` of the 0-1 valued matrix
`fun x y => if B x y then 1 else 0`: the fraction of entries equal to `true`.
On nonempty finite types this is the fraction of `true` entries; on empty
types it is the junk value `0`. -/
noncomputable def density {X Y : Type*} [Fintype X] [Fintype Y]
    (B : X → Y → Bool) : ℝ :=
  mean (fun x y => if B x y then 1 else 0)

/-- **Grid average.** For `A : X → Y → NNReal` on finite types and `k, l : ℕ`,
the `(k,l)`-grid average is the average over all `k`-tuples `x : Fin k → X`
and `l`-tuples `y : Fin l → Y` of `∏ i, ∏ j, A (x i) (y j)`, i.e.
`𝔼_{x_1,…,x_k} 𝔼_{y_1,…,y_l} ∏_{i=1}^k ∏_{j=1}^l A(x_i,y_j)`. On nonempty
finite `X`, `Y` with `k, l ≥ 1` the divisor `|X|^k * |Y|^l` is nonzero, so
this is the genuine expectation; values on empty types or zero parameters are
junk outside the mathematical domain. -/
noncomputable def gridAverage {X Y : Type*} [Fintype X] [Fintype Y]
    (A : X → Y → NNReal) (k l : ℕ) : ℝ :=
  (∑ x : Fin k → X, ∑ y : Fin l → Y,
      ∏ i : Fin k, ∏ j : Fin l, (A (x i) (y j) : ℝ)) /
    (Fintype.card X ^ k * Fintype.card Y ^ l : ℝ)

/-- **The $(k,\ell)$-grid norm.** For `A : X → Y → NNReal` on finite types and
`k, l : ℕ`, `‖A‖_{U(k,l)}` is the `1/(k*l)` real power of the `(k,l)`-grid
average. On nonempty finite `X`, `Y` with `k, l ≥ 1` this is the grid norm
`(𝔼_{x_1,…,x_k} 𝔼_{y_1,…,y_l} ∏_{i,j} A(x_i,y_j))^{1/(kl)}`. Values on empty
types or zero parameters are junk.

Remark (not proved here): on nonempty finite `X`, `Y` with `k, l ≥ 1` the grid norm is at
least the mean `𝔼[A]`, with near-equality for random-like matrices.

Sources: Z. Kelley, S. Lovett and R. Meka, "Explicit separations between
randomized and deterministic Number-on-Forehead communication", ECCC TR23-124
(2023), arXiv:2308.12451; A. Abboud, N. Fischer, Z. Kelley, S. Lovett and
R. Meka, "New Graph Decompositions and Combinatorial Boolean Matrix
Multiplication Algorithms", STOC (2024), arXiv:2311.09095; Z. Kelley and
R. Meka, "Strong Bounds for 3-Progressions", FOCS (2023), arXiv:2302.05537. -/
noncomputable def gridNorm {X Y : Type*} [Fintype X] [Fintype Y]
    (A : X → Y → NNReal) (k l : ℕ) : ℝ :=
  Real.rpow (gridAverage A k l) (1 / ((k * l : ℕ) : ℝ))

/-- **Grid-regular matrices.** A nonnegative matrix `A` is grid-regular with
parameters `k, l, ε` if `‖A‖_{U(k,l)} ≤ (1 + ε) * 𝔼[A]` for the specified
`gridNorm`: it has no dense combinatorial-rectangle structure detectable by
`k × l` grids. For a Boolean matrix `B` the notion is the instance
`A := fun x y => if B x y then 1 else 0`, with `𝔼[A]` the density `δ`. The
mathematical domain is nonempty finite index types with `k, l ≥ 1`.

Sources: Z. Kelley, S. Lovett and R. Meka, "Explicit separations between
randomized and deterministic Number-on-Forehead communication", ECCC TR23-124
(2023), arXiv:2308.12451; A. Abboud, N. Fischer, Z. Kelley, S. Lovett and
R. Meka, "New Graph Decompositions and Combinatorial Boolean Matrix
Multiplication Algorithms", STOC (2024), arXiv:2311.09095. -/
noncomputable def IsGridRegular {X Y : Type*} [Fintype X] [Fintype Y]
    (A : X → Y → NNReal) (k l : ℕ) (ε : ℝ) : Prop :=
  gridNorm A k l ≤ (1 + ε) * mean A

/-- **Left-lower-bounded matrices.** `A : X → Y → NNReal` is
`ε`-left-lower-bounded if every row average is at least `(1 - ε)` times the
global mean: `𝔼_{y} A(x,y) ≥ (1 - ε) * 𝔼[A]` for all `x`. The mathematical
domain is nonempty finite index types.

Source: Z. Kelley, S. Lovett and R. Meka, "Explicit separations between
randomized and deterministic Number-on-Forehead communication", ECCC TR23-124
(2023), arXiv:2308.12451, Definition 2.6. -/
noncomputable def IsLeftLowerBounded {X Y : Type*} [Fintype X] [Fintype Y]
    (A : X → Y → NNReal) (ε : ℝ) : Prop :=
  ∀ x, (∑ y, (A x y : ℝ)) / (Fintype.card Y : ℝ) ≥ (1 - ε) * mean A

/-- **Normalized product.** For `A : X → Z → NNReal` and `B : Y → Z → NNReal`,
`(A ∘ B)(x,y) = 𝔼_{z} A(x,z) * B(y,z)` is the average over the middle index,
and the normalized product is `D(x,y) = (A∘B)(x,y) / (𝔼[A] * 𝔼[B])`: the ratio
of the 2-path average between `x` and `y` to its random-case expectation. On
nonempty finite types with nonzero `A`, `B` the divisors are nonzero; values
on empty types or zero matrices are junk.

Source: Z. Kelley, S. Lovett and R. Meka, "Explicit separations between
randomized and deterministic Number-on-Forehead communication", ECCC TR23-124
(2023), arXiv:2308.12451, Section 2.3. -/
noncomputable def normalizedProduct {X Y Z : Type*} [Fintype X] [Fintype Y]
    [Fintype Z] (A : X → Z → NNReal) (B : Y → Z → NNReal) : X → Y → ℝ :=
  fun x y => ((∑ z, (A x z : ℝ) * (B y z : ℝ)) / (Fintype.card Z : ℝ)) /
    (mean A * mean B)

/-- **Moment ($L^k$) norm.** For `f : X → Y → ℝ` on finite types and `k : ℕ`,
`‖f‖_k = (𝔼_{x,y} |f(x,y)|^k)^{1/k}`. On nonempty finite types with `k ≥ 1`
this is the `k`-th root of the uniform `k`-th absolute moment of `f`; for example, the
constant function `-2` has `k = 2` moment `4` and norm `2`. Values on empty types or
`k = 0` are junk.

Source: Z. Kelley, S. Lovett and R. Meka, "Explicit separations between
randomized and deterministic Number-on-Forehead communication", ECCC TR23-124
(2023), arXiv:2308.12451, Section 3. -/
noncomputable def lpNorm {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → ℝ) (k : ℕ) : ℝ :=
  Real.rpow ((∑ x, ∑ y, |f x y| ^ k) / (Fintype.card X * Fintype.card Y : ℝ))
    (1 / (k : ℝ))

end Cslib.Complexity.GridRegularity
