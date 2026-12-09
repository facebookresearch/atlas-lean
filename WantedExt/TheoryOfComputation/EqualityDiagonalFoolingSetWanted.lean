/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.FoolingSet
public import MathlibExt.Computability.CommunicationComplexity.Deterministic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Pi

/-!
# Diagonal fooling set for equality

For every `n ≥ 0`, the diagonal `S_n = {(x, x) : x ∈ {0,1}^n}`, as
`(Finset.univ : Finset (Fin n → Bool)).diag`, is a `1`-fooling set of size `2^n` for the
equality function `EQ_n`, so every cover of `EQ_n`'s `1`-fiber by monochromatic-`1`
rectangles has at least `2^n` rectangles.

The fooling-set interface is `Protocol.IsFoolingSet`; the rectangle-cover clause follows
from the counting step `Cslib.Complexity.FoolingSet.fooling_card_le`, since the diagonal
lies in the `1`-fiber. Membership in the diagonal is `Finset.mem_diag`: the two bit strings
agree.

## References

* E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press,
  1997, Section 1.3.
* S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge
  University Press, 2009, Section 13.2.1.
-/

@[expose] public section

namespace MathlibExt.TheoryOfComputation.EqualityDiagonalFoolingSetWanted

open MathlibExt.Computability.CommunicationComplexity
open Cslib.Complexity.FoolingSet

/-- The diagonal `S_n = {(x, x) : x ∈ {0,1}^n}`, as `(Finset.univ).diag`, is a `1`-fooling
set of size `2^n` for equality `EQ_n`, so every cover of `EQ_n`'s `1`-fiber by
monochromatic-`1` rectangles has at least `2^n` rectangles.

Sources: E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University
Press, 1997, Section 1.3, https://doi.org/10.1017/CBO9780511574948; S. Arora and B. Barak,
*Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, Section
13.2.1, https://doi.org/10.1017/CBO9780511804090. -/
public theorem_wanted eq_diagonal_fooling_set (n : ℕ) :
  Protocol.IsFoolingSet (eqFn n) (Finset.univ : Finset (Fin n → Bool)).diag true ∧
  ((Finset.univ : Finset (Fin n → Bool)).diag).card = 2 ^ n ∧
  ∀ rects : List (Finset (Fin n → Bool) × Finset (Fin n → Bool)),
    (∀ r ∈ rects, RectMono (fun p => eqFn n p.1 p.2) r.1 r.2) →
    (∀ x y, eqFn n x y = true → ∃ r ∈ rects, x ∈ r.1 ∧ y ∈ r.2) →
    2 ^ n ≤ rects.length

end MathlibExt.TheoryOfComputation.EqualityDiagonalFoolingSetWanted
