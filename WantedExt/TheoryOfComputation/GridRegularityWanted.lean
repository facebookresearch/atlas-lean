/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.GridRegularity
public import Mathlib.Algebra.Group.Even
public import Mathlib.Algebra.Order.Floor.Defs

@[expose] public section

namespace Cslib.GridRegularityWanted

/-!
# Grid norms and grid regularity of Boolean matrices (Kelley–Lovett–Meka)

The key regularity-to-uniformity theorem for the grid norms and grid regularity of
`CSLibExt.Complexity.GridRegularity`. Let `A` and `B` be nonzero nonnegative matrices on
nonempty finite index types, `k` a positive even integer and `0 < ε < 1/20`. If both are
grid-regular at `(2, ⌈k/ε⌉)` with parameter `ε` and every row of each has mean at least
`(1 - ε)` times that matrix's global mean, then the normalized product `D` satisfies
`‖D - 1‖ₖ ≤ 20ε`. Grid regularity alone does not give this: at grid size `(1,1)` the grid norm
is the mean, so every matrix is grid-regular there, including two half-dense matrices whose
product has no two-paths at all.
-/

open scoped BigOperators
open Cslib.Complexity.GridRegularity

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
