# Irreducibility of the Selmer family over the rationals

For $n\in\mathbb N$ with $n\ne1$, the polynomial $X^n-X-1$ is irreducible in $\mathbb Q[X]$. Here $n=0$ is included and gives $-X$. For $n\geq2$ the assertion rules out a factorization into positive-degree polynomials with rational coefficients, not merely a rational root.

## Related results

- [Irreducibility of the Selmer family over the integers](selmer-over-the-integers.md)
- [Discriminants of power bases](https://github.com/facebookresearch/atlas-lean/blob/49b7f1874ec7f41e67cf7b1af9ed734d99a0ec5a/graph/roadmap/RingTheory/algebras-and-differentials/norm-and-trace-of-algebras/discriminants-of-power-bases/README.md)

## Sources

- Ernst S. Selmer, [*On the irreducibility of certain trinomials*](https://doi.org/10.7146/math.scand.a-10478), *Math. Scand.* 4 (1956), §1, p. 287 and (1.5), p. 288; Theorem 1, pp. 289–290, for the trinomial family over the rationals with $n\geq2$.
- Keith Conrad, [*Irreducibility of $x^n-x-1$*](https://kconrad.math.uconn.edu/blurbs/ringtheory/irredselmerpoly.pdf), PDF dated 10 August 2026, Theorem 1.1, p. 1, states the rational result for $n\geq2$; the pinned theorem separately includes $n=0$.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.X_pow_sub_X_sub_one_irreducible_rat](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Selmer.lean#L69 "Polynomial.X_pow_sub_X_sub_one_irreducible_rat").
