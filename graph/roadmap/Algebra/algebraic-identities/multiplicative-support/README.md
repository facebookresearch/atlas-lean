# Multiplicative support

For a function f taking values in a type with a distinguished element 1, its multiplicative support is the set of inputs x for which f(x) differs from 1.

## Idea

The definition itself needs no multiplication. When the values lie in a monoid, factors indexed outside the multiplicative support can be omitted from a finite product because they are all the identity.

## Statements

- [Multiplicative support](statement.md) — `Function.mulSupport`.

## In Mathlib

- [The support of a product lies in the union of the factor supports — `Function.mulSupport_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Support.lean#L32 "Function.mulSupport_mul")
- [Finiteness of support along a fiber — `Function.mulSupport_along_fiber_finite_of_finite`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Notation/FiniteSupport.lean#L22 "Function.mulSupport_along_fiber_finite_of_finite")
- [Support bounds for pointwise lattice joins — `Function.mulSupport_sup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Group/Indicator.lean#L33 "Function.mulSupport_sup")
