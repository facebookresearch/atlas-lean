# When an integer quadratic factors as a formal power series

Let $p$ be a prime, let $n,m\ge 1$ be integers, and let $\alpha,\beta\in\mathbb Z$ with $p\nmid\alpha$ and $p\nmid\beta$. Set

$$f(X)=p^n+p^m\beta X+\alpha X^2.$$

Then $f$ is reducible in $\mathbb Z[[X]]$ **if and only if** it is reducible in $\mathbb Z_p[X]$, where $\mathbb Z_p$ is the ring of $p$-adic integers. On the left the factors are formal power series with integer coefficients; on the right they are polynomials with $p$-adic integer coefficients. In both cases a factorization must have two nonunit factors. The prime $2$ is included.

## Depends on

- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md), with the same polynomial viewed over the integers and over the $p$-adic integers.
- [The ring of p-adic integers](../../../../NumberTheory/p-adic-numbers/p-adic-integers-perfections-and-tilts/p-adic-integers.md), for the coefficients of the polynomial factors.
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md), for factorization into nonunits. An integer formal power series is a unit exactly when its constant term is $1$ or $-1$ (Birmajer–Gil–Weiner, §2(i), p. 2).

## Proof depends on

- The coefficient of $X^k$ in a product of two formal series is $\sum_{i=0}^k a_i b_{k-i}$ (`PowerSeries.coeff_mul` at the Mathlib pin). Birmajer–Gil–Weiner use these equations to construct integer factors in Proposition 3.1(i), pp. 5–6.
- [Approximations as sums of p-adic digits](../../../../NumberTheory/p-adic-numbers/p-adic-expansions/appr-eq-sum-padic-digit.md), for an integer representative of a $p$-adic root modulo $p^m$ in Proposition 3.1(i), p. 6.
- [Bézout’s identity for a greatest common divisor](../../../../RingTheory/factorization-domains/euclidean-domains/bezout.md), over $\mathbb Z$, for solvability of the coprime linear equations in the coefficient recursion (v1, Proposition 3.1(i), p. 6).
- Birmajer–Gil–Weiner, Theorem 3.11, p. 10: for odd $p$, Propositions 3.1–3.2 compare the $p$-adic discriminant test with the coefficient equations for integer series factors.
- [Units of $\mathbb{Z}_p$ with square residues are squares, for odd $p$](../../../../NumberTheory/p-adic-numbers/local-fields-units-and-extensions/hilbert-symbol/odd-formula/is-square-of-is-square-to-zmod.md), for the unit part of the discriminant in the odd-prime comparison (v1, Proposition 3.1(i), p. 5; Theorem 3.11, p. 10).
- Birmajer–Gil–Weiner, Theorem 4.5, p. 14: for $p=2$, Propositions 4.1–4.4 supply the separate comparison using the square conditions in $\mathbb Z_2$.
- [Squares among the units of $\mathbb{Z}_2$](../../../../NumberTheory/p-adic-numbers/local-fields-units-and-extensions/hilbert-symbol/two-formula/is-square-unit-iff-to-zmod-pow-three-eq.md), for the congruence modulo $8$ used in the dyadic comparison (v1, Propositions 4.1–4.4, pp. 11–14; Theorem 4.5, p. 14).
- [Quadratic reducibility when twice the linear exponent is smaller](reducibility-with-small-linear-exponent.md)
- [Quadratic irreducibility in the odd-exponent case](irreducibility-with-odd-constant-exponent.md)
- [Scaling a series factorization to a prime-square constant term](scale-to-prime-square-constant-term.md)
- [Dyadic quadratic irreducibility when the constant exponent is twice the linear exponent](dyadic-irreducibility-at-equal-valuation.md)

## Expansion


The cases $2m<n$ and $2m>n$ with $n$ odd are settled for every prime, as is the dyadic boundary $n=2m$. For odd $p$ and $n=2\nu\le 2m$, the scaling lemma reduces a series factorization to the prime-square case; the comparison from that normalized series factorization to the $p$-adic polynomial ring and the construction back to the original integer series remain. For $p=2$, the comparison remains for $n=2\nu<2m$, where the source separates $m=\nu+1$ from $m>\nu+1$. The series constructions must retain nonunit constant terms in both factors.

## Related results

- [When a polynomial is irreducible as a formal power series](https://github.com/facebookresearch/atlas-lean/blob/c277b3668b93f132f459e5c06285e0fef787df74/graph/roadmap/RingTheory/formal-power-series/power-series-quotients-and-subrings/irreducibility-over-a-principal-ideal-domain/polynomial-input.md). Elliott's criterion over a principal ideal domain tests the constant terms of polynomial factors over the completion; the quadratic theorem here tests reducibility in $\mathbb Z_p[X]$ itself.

## Sources

- Daniel Birmajer, Juan B. Gil and Michael D. Weiner, [*Factorization of quadratic polynomials in the ring of formal power series over $\mathbb Z$*](https://doi.org/10.1142/S021949880700265X), *Journal of Algebra and Its Applications* **6** (2007), no. 6, 1027–1037. Locators refer to [arXiv:0706.0725v1](https://arxiv.org/pdf/0706.0725v1): Main Theorem, p. 1; §2, p. 2, for units of the series ring; Theorem 3.11, p. 10, for odd primes; Theorem 4.5, p. 14, for $p=2$.
