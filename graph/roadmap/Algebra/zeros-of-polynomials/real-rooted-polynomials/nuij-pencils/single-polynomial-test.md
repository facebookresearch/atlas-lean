# A single polynomial test for a Nuij sequence

Fix $d\ge1$ and $a=(a_1,\ldots,a_d)\in\mathbb R^d$. For a real polynomial $p$ of degree $d$ and a real parameter $s$, form the derivative pencil

$$
p_a(z,s)=p(z)+\sum_{k=1}^{d}a_ks^k p^{(k)}(z),
$$

where $p^{(k)}$ denotes the $k$-th ordinary derivative in $z$. Call $a$ a **Nuij sequence** if $p_a(\cdot,s)$ has only real zeros for every real-rooted $p$ of degree $d$ and every $s\in\mathbb R$.

The Nuij condition on $a$ is equivalent to real-rootedness of the single polynomial

$$
q_a(z)=z^d+\sum_{k=1}^{d}a_k\frac{d!}{(d-k)!}\,z^{d-k}.
$$

This test uses the one input $p(z)=z^d$ at $s=1$; the preservation property itself is not restricted to monic inputs or to simple roots.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) and [Real-rooted polynomials](../is-real-rooted.md), for real polynomials of degree $d$ whose complex zeros are all real.
- [Comparing repeated ordinary differentiation with a Hasse derivative](../../../polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/iterated-ordinary-derivative.md) and [The Hasse derivative of a monomial](../../../polynomials/univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/monomials.md), for ordinary derivative order $k$ and the falling factorial multiplying $z^{d-k}$ in the test polynomial.
- Kurdyka–Paunescu, Definition 1.2 and (1.1) (v1, p. 1), for the quantifiers over the input and the real parameter.

## Proof depends on

- [Stable polynomials](../../stable-polynomials/is-stable.md) and the Borcea–Brändén criterion recalled in Kurdyka–Paunescu, Theorem 2.2 (v1, p. 3): stability of the two-variable symbol $T((z+w)^d)$ suffices for a complex linear operator $T$ on polynomials of degree at most $d$ to preserve stability up to zero: every stable input is sent to a stable polynomial or zero.
- Kurdyka–Paunescu, Lemma 2.3 (v1, pp. 3–4): for $T(p)=p_a(\cdot,1)$ the symbol is $q_a(z+w)$. If $q_a$ is real-rooted, the sum of two numbers in the open upper half-plane cannot be its zero.
- [Conjugation-invariant polynomials with roots in the closed lower half-plane are real-rooted](../is-real-rooted-of-map-star-eq-self-of-ro.md) applies to the stable output at $s=1$: its coefficients are real and its degree is $d$, so it is nonzero (Kurdyka–Paunescu, proof of Theorem A, v1, p. 4).
- Kurdyka–Paunescu, end of the proof of Theorem A (v1, pp. 4–5): scaling the coefficients $a_k$ by $s^k$ reduces the case $s\ne0$ to the test at one; at zero the pencil is $p$ itself.
- [Real-rootedness preservation at parameter one](preservation-at-one.md)
- [Scaling the Nuij test polynomial](scaling-the-test-polynomial.md)

## Expansion


Use the two-variable symbol identity and the stable-symbol criterion to prove preservation at parameter one. For each nonzero real parameter, scale the test polynomial and apply the parameter-one result to the scaled coefficients. At zero the pencil is the input polynomial; necessity follows by testing the monomial $z^d$ at parameter one. The remaining proof dependency is the stable-symbol implication in the Borcea–Brändén criterion for complex polynomials of bounded degree.

## Sources

- Krzysztof Kurdyka and Laurentiu Paunescu, *Nuij type pencils of hyperbolic polynomials*, Canadian Mathematical Bulletin **60** (2017), no. 3, 561–570. Locators for [arXiv:1504.03665v1](https://arxiv.org/abs/1504.03665v1): Definition 1.2 and (1.1), p. 1; Theorem A and (1.2), p. 2; Theorem 2.2 (Borcea–Brändén as recalled), Lemma 2.3 and proof of Theorem A, pp. 3–5.
