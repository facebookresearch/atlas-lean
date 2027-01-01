# Real-rootedness preservation at parameter one

**Lemma (Kurdyka–Paunescu, proof of Theorem A, p. 4).** Let $d\ge 1$ be an integer and $a=(a_1,\ldots,a_d)\in\mathbb R^d$. Suppose the polynomial

$$
q_a(z)=z^d+\sum_{k=1}^{d}a_k\frac{d!}{(d-k)!}z^{d-k}
$$

has only real zeros. For every nonzero real polynomial $p$ of degree at most $d$ with only real zeros, the polynomial

$$
T_a(p)(z)=p(z)+\sum_{k=1}^{d}a_k p^{(k)}(z)
$$

also has only real zeros. Here $p^{(k)}$ denotes the $k$-th ordinary derivative in $z$.

## Depends on

- [Real-rooted polynomials](../is-real-rooted.md), for the condition on the zeros of the input and output.

## Proof depends on

- [Stable polynomials](../../stable-polynomials/is-stable.md), for the upper-half-plane nonvanishing condition on the symbol and the univariate polynomials.
- [The two-variable symbol of the Nuij operator](two-variable-symbol.md), which identifies $T_a((z+w)^d)$ with $q_a(z+w)$.
- The [stable-symbol implication of the Borcea–Brändén criterion](../../stable-polynomials/algebraic-symbols-for-stability-preservers/complex-linear-preservers.md) (Kurdyka–Paunescu, Theorem 2.2(ii), v1, p. 3).
- [Conjugation-invariant polynomials with roots in the closed lower half-plane are real-rooted](../is-real-rooted-of-map-star-eq-self-of-ro.md), to pass from stability of the output to real-rootedness.

## Proof

The derivative formula extends $T_a$ to a complex-linear map from $\mathbb C_d[z]$ to itself, where $\mathbb C_d[z]$ is the space of complex polynomials in $z$ of degree at most $d$. Its two-variable symbol is $T_a((z+w)^d)=q_a(z+w)$ by Lemma 2.3. If $z$ and $w$ both lie in the open upper half-plane, then so does $z+w$, so $q_a(z+w)$ cannot vanish there. The real-rooted input $p$ is stable, and the output $T_a(p)$ has real coefficients and is nonzero because positive-order derivatives do not change the leading term of the sum. The stable-symbol criterion therefore gives stability of $T_a(p)$. A zero in the lower half-plane would have a conjugate zero in the upper half-plane, contradicting stability.

## Expansion

Formalize the Borcea–Brändén implication from stability of the two-variable symbol to sending every stable complex polynomial of degree at most $d$ to a stable polynomial or zero (Kurdyka–Paunescu, Theorem 2.2(ii), v1, p. 3).

## Sources

- Krzysztof Kurdyka and Laurentiu Paunescu, *Nuij type pencils of hyperbolic polynomials*, Canadian Mathematical Bulletin **60** (2017), no. 3, 561–570. [arXiv:1504.03665v1](https://arxiv.org/abs/1504.03665v1), Definition 2.1, Theorem 2.2(ii), and equation (2.2), p. 3; Lemma 2.3, pp. 3–4; proof of Theorem A after Lemma 2.3, p. 4.
