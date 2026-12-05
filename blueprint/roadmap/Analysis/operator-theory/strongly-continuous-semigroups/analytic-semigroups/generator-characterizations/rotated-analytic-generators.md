# Generators of rotated bounded analytic semigroups

If T is bounded analytic on Σ_ψ and |θ|<ψ, then T_θ(t)=T(exp(iθ)t), t≥0, is a bounded C0 semigroup with generator exp(iθ)A and the original domain D(A).

## Proof sketch

The defining identities and strong sectorial limit give a bounded C0 semigroup with generator B. Rotate the Laplace integral for R_1(A) from the positive ray to exp(iθ) times that ray. Cauchy on the intervening sector applies; the small arc is O(r) and the large arc decays exponentially because |θ|<π/2. This gives R_1(A)=exp(iθ)R_(exp(iθ))(B). By the defining inverse equation the latter is R_1(exp(-iθ)B). Equality of the bounded inverses identifies their domains and operators, hence B=exp(iθ)A.

## Depends on

- [Bounded analytic semigroups](bounded-analytic-semigroup.md)

## Proof depends on

- [Complex Laplace resolvents of a C0 semigroup](complex-laplace-generator-resolvent.md)
- [Banach-valued Cauchy theorem on a star-shaped domain](../contour-construction/banach-cauchy-starshaped.md)
- [Resolvents of closed Banach-space operators](../sectorial-resolvents/closed-banach-operator-resolvent.md)

## Sources

- Roland Schnaubelt, Evolution Equations, Karlsruhe Institute of Technology lecture notes, version19 March2026, based on winter2023/24 — [source edition](https://iana.math.kit.edu/downloads/iana3/schnaubelt/Skripten/evgl-skript.pdf), Theorem2.25, step1, printed p.63.
