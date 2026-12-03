/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace Cslib.GridRegularityWanted

/-!
# Grid norms and grid regularity of Boolean matrices (Kelley–Lovett–Meka)

The `(k,ℓ)`-grid norm, the grid-regularity notion for Boolean matrices, and
the key regularity-to-uniformity theorem: the normalized product of two
grid-regular nonnegative matrices is close to uniform, so in a three-layer
graph with grid-regular edge sets the number of 2-paths between most
left-right pairs is close to its expectation.
-/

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
`(𝔼_{x_1,…,x_k} 𝔼_{y_1,…,y_l} ∏_{i,j} A(x_i,y_j))^{1/(kl)}`; there it is always
at least the mean `𝔼[A]`, with near-equality for random-like matrices. Values
on empty types or zero parameters are junk.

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
this is the usual normalized `k`-th moment; values on empty types or `k = 0`
are junk.

Source: Z. Kelley, S. Lovett and R. Meka, "Explicit separations between
randomized and deterministic Number-on-Forehead communication", ECCC TR23-124
(2023), arXiv:2308.12451, Section 3. -/
noncomputable def lpNorm {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → ℝ) (k : ℕ) : ℝ :=
  Real.rpow ((∑ x, ∑ y, |f x y| ^ k) / (Fintype.card X * Fintype.card Y : ℝ))
    (1 / (k : ℝ))

/-- **Regular matrices have uniform products (Kelley–Lovett–Meka).** Let `A`
and `B` be nonzero nonnegative matrices on nonempty finite sets, `k ≥ 1` an
even moment order, `0 < ε < 1/20`, and `p = ⌈k/ε⌉`. If `A` and `B` are both
`U(2,p)`-regular (`‖·‖_{U(2,p)} ≤ (1+ε)𝔼[·]`) and `ε`-left-lower-bounded, then
the normalized product `D = (A∘B)/(𝔼[A]𝔼[B])` satisfies `‖D - 1‖_k ≤ 20ε`:
the product is close to uniform, so for most left-right pairs the 2-path
count is close to its expectation. For Boolean `A`, `B`, `D(x,y)` is the
number of 2-paths `x-z-y` divided by `|Z| * 𝔼[A] * 𝔼[B]`.

Sources: Z. Kelley, S. Lovett and R. Meka, "Explicit separations between
randomized and deterministic Number-on-Forehead communication", ECCC TR23-124
(2023), arXiv:2308.12451, Lemma 4.8; A. Abboud, N. Fischer, Z. Kelley,
S. Lovett and R. Meka, "New Graph Decompositions and Combinatorial Boolean
Matrix Multiplication Algorithms", STOC (2024), arXiv:2311.09095, Theorem 2.1;
Z. Kelley and R. Meka, "Strong Bounds for 3-Progressions", FOCS (2023),
arXiv:2302.05537. -/
public theorem_wanted grid_regular_product_uniform {X Y Z : Type*}
    [Fintype X] [Fintype Y] [Fintype Z] [Nonempty X] [Nonempty Y] [Nonempty Z]
    (A : X → Z → NNReal) (B : Y → Z → NNReal) (k : ℕ) (ε : ℝ)
    (hk : 0 < k) (hk_even : Even k) (hε : 0 < ε) (hε' : ε < 1 / 20)
    (hA : ∃ x z, A x z ≠ 0) (hB : ∃ y z, B y z ≠ 0)
    (hA_reg : IsGridRegular A 2 (Nat.ceil ((k : ℝ) / ε)) ε)
    (hB_reg : IsGridRegular B 2 (Nat.ceil ((k : ℝ) / ε)) ε)
    (hA_lb : IsLeftLowerBounded A ε) (hB_lb : IsLeftLowerBounded B ε) :
    lpNorm (fun x y => normalizedProduct A B x y - 1) k ≤ 20 * ε

end Cslib.GridRegularityWanted
