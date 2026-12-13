# The normal form of a pole-free elliptic function is constant

Let `L` be a period pair, with lattice `Λ = ℤ ω₁ + ℤ ω₂`, and let `f` be an
[elliptic function](is-elliptic-function.md) for `L`: meromorphic on `ℂ` and `Λ`-periodic. If the order of `f` at every
point of `ℂ` is nonnegative, then there is a constant `c ∈ ℂ` such that `f` agrees with `c` on a punctured
neighbourhood of every point.

Proof (worked out here): the meromorphic normal form of `f` agrees with `f` on punctured neighbourhoods, is analytic
on `ℂ` because the orders are nonnegative, and is `Λ`-periodic because its value at each point is the limit of `f`.
It is therefore bounded by its values on the compact closure of a fundamental parallelogram, and constant by
Liouville's theorem.

## Expansion

Statement prerequisites:

- [Elliptic functions](is-elliptic-function.md)

## Sources

- Worked out here; the statement is the classical first Liouville theorem for elliptic functions.
