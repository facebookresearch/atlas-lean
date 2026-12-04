/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Numerical.VeltkampSplit

/-!
# Nonoverlapping floating-point expansions

A finite list of binary floating-point numbers of a common natural-number precision can
represent an exact sum in a linearly ordered field with a floor function. We define when the
list is nonoverlapping or nonadjacent, using the unbounded-exponent model. Neither predicate
imposes the magnitude ordering used by the source's algorithms.

## References

* Jonathan Richard Shewchuk, *Adaptive Precision Floating-Point Arithmetic and Fast Robust
  Geometric Predicates*, Discrete & Computational Geometry 18(3), 305–363 (1997), §2.1
  (footnote 2 gives the grid criterion in the report CMU-CS-96-140R).
  <https://people.eecs.berkeley.edu/~jrs/papers/robustr.pdf>
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.FloatingPoint

variable {K : Type*} [Field K] [LinearOrder K]

@[expose] public section

/-- **Nonoverlapping floating-point expansion.** In a linearly ordered field `K` with a
floor function, the finite list `xs` represents `x` at natural-number precision `p` if its exact
sum is `x`, each entry satisfies `IsFloat p` (binary significand of at most `p` bits and unbounded
exponent), and entries at every pair of distinct positions satisfy `Nonoverlapping`. That relation
uses the strict power-of-two grid inequality and permits zero to pair with any floating-point
component. The list need not be sorted; the empty list represents exactly zero.

See Jonathan Richard Shewchuk, *Adaptive Precision Floating-Point Arithmetic and Fast Robust
Geometric Predicates*, §2.1 (footnote 2 in CMU-CS-96-140R). -/
def IsNonoverlappingExpansion [IsStrictOrderedRing K] [FloorRing K]
    (p : ℕ) (x : K) (xs : List K) : Prop :=
  xs.sum = x ∧ (∀ a ∈ xs, IsFloat p a) ∧ xs.Pairwise Nonoverlapping

/-- **Nonadjacent floating-point expansion.** In a linearly ordered field `K` with a floor
function and at natural-number precision `p`, this is a nonoverlapping expansion `xs` of `x`
(with unbounded exponents) such that for entries `a`, `b` at distinct positions, `2 * a` and `b`
are nonoverlapping and `a` and `2 * b` are nonoverlapping. Doubling is exact. As for a
nonoverlapping expansion, no sorting is required and the empty list represents exactly zero.

See Jonathan Richard Shewchuk, *Adaptive Precision Floating-Point Arithmetic and Fast Robust
Geometric Predicates*, §2.1 (definition of adjacency). -/
def IsNonadjacentExpansion [IsStrictOrderedRing K] [FloorRing K]
    (p : ℕ) (x : K) (xs : List K) : Prop :=
  IsNonoverlappingExpansion p x xs ∧
    xs.Pairwise (fun a b => Nonoverlapping (2 * a) b ∧ Nonoverlapping a (2 * b))

end

end Cslib.Algorithms.Lean.FloatingPoint
