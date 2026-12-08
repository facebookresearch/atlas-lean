# The separable BAP sequence criterion

For a separable Banach space, BAP is equivalent to the existence of a sequence of finite-rank operators converging pointwise to identity. Such a sequence is uniformly norm bounded by Banach–Steinhaus.

## Proof sketch

A BAP constant permits approximating the first n points of a countable dense set with error1/n, and the uniform bound extends convergence to all vectors. Conversely each pointwise-convergent sequence is pointwise bounded, hence uniformly operator bounded; use compact-uniform convergence.

## Depends on

- [The bounded approximation property](bounded-approximation-property.md)

## Proof depends on

- [Bounded pointwise convergence is uniform on compact sets](bounded-pointwise-compact-uniform-convergence.md)

## Sources

- S. J. Szarek, A Banach space without a basis which has the bounded approximation property, Acta Mathematica159 (1987),81–98 — [source edition](https://doi.org/10.1007/BF02392555), Introduction, printed p81, sequence definition.
- The mathlib community, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/Banach.lean), Banach–Steinhaus.
