# Linear powers detected by Hasse derivatives in prime-power and twice-prime-power degrees

Let $K$ be a field of characteristic zero. Fix a prime $p$ and a nonnegative integer $k$, and take $d=p^k$ or $d=2p^k$. Let $P\in K[X]$ be monic of degree $d$. Write $D_iP$ for its Hasse derivative of order $i$, that is, the coefficient of $T^i$ in $P(X+T)$.

The following conditions are equivalent:

1. For each $i$ with $1\le i<d$, the polynomial $\gcd(P,D_iP)$ has positive degree.
2. There is an $\alpha\in K$ for which $P=(X-\alpha)^d$.

In the first condition the common factor is allowed to depend on the derivative order.

## Depends on

- [Field](../../../../rings-and-fields/field.md) and [Polynomials in one variable over a semiring](../../polynomial-ring.md) provide the coefficient field and polynomial ring; the leading coefficient of $P$ is one.
- [Characteristic of a field](../../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md), for the hypothesis that $K$ has characteristic zero.
- [Prime number](../../../../../NumberTheory/primes-primality/prime-number.md), for the restriction on $d$.
- [Hasse differentiation of order $k$](../definition.md) specifies the derivative in each gcd; [Comparing repeated ordinary differentiation with a Hasse derivative](../iterated-ordinary-derivative.md) explains the factorial normalization in characteristic zero.
- [The greatest common divisor generates the two-element ideal](../../../../../RingTheory/factorization-domains/euclidean-domains/gcd-generates-pair.md), for the gcd convention in $K[X]$; multiplying a nonzero gcd by a nonzero scalar does not affect its degree.

## Proof depends on

- In §2, Proposition 2.1, the authors encode a counterexample by a point of a weighted projective scheme cut out by resultants after translating a root to zero; the resultant detects a common factor of positive degree.
- Proposition 2.2 uses properness over $\mathbb Z$ to pass from an empty geometric fiber in a suitable prime characteristic to characteristic zero.
- [Kummer's theorem for multinomial coefficients](../../../deep-power-sum-congruences/padic-val-nat-multinomial-eq-sum-carries.md), in its binomial case, gives the divisibility used in Lemma 2.4 and the prime-power calculation of Proposition 2.5.
- Proposition 2.3 settles degree two, and Proposition 2.6 uses a Frobenius power over the algebraic closure of the prime field to reduce the case of degree $2p^k$ to degree two.

## Expansion

Formalize the degree-restricted equivalence in the authors' Theorem, with one gcd test for each derivative order.

## Sources

- H.-C. Graf von Bothmer, O. Labs, J. Schicho and C. van de Woestijne, [*The Casas-Alvero conjecture for infinitely many degrees*](https://doi.org/10.1016/j.jalgebra.2007.06.017), *Journal of Algebra* **316** (2007), no. 1, 224–230. Locators for [arXiv:math/0605090v2](https://arxiv.org/abs/math/0605090v2): conjecture and derivative convention, pp. 1–2; unnumbered Theorem, pp. 2 and 4; §2, Propositions 2.1–2.3, Lemma 2.4 and Propositions 2.5–2.6, with the proof concluding on p. 5.
- Mathlib, [`Polynomial.resultant_eq_zero_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Resultant/Basic.lean#L912 "Polynomial.resultant_eq_zero_iff"), for the resultant criterion over a field when one input is nonzero, not for the degree-restricted equivalence.
