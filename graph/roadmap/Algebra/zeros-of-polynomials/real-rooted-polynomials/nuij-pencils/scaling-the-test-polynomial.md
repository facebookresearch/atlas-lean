# Scaling the Nuij test polynomial

**Lemma (Kurdyka–Paunescu, proof of Theorem A, p. 5).** Let $d\ge 1$ be an integer. For each $b=(b_1,\ldots,b_d)\in\mathbb R^d$, write

$$
q_b(z)=z^d+\sum_{k=1}^{d}b_k\frac{d!}{(d-k)!}z^{d-k}.
$$

Let $a=(a_1,\ldots,a_d)\in\mathbb R^d$ and let $s$ be a nonzero real number. Set $a(s)=(s a_1,s^2 a_2,\ldots,s^d a_d)$. If $q_a$ has only real zeros, then so does $q_{a(s)}$.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), for substitution in the coefficient formula.
- [Real-rooted polynomials](../is-real-rooted.md), for the condition on the zeros.

## Proof

In $q_{a(s)}(s z)$ the factor $s^k$ in the coefficient of degree $d-k$ combines with $s^{d-k}$ from the substitution, so

$$
q_{a(s)}(s z)=s^d q_a(z).
$$

If $u$ is a complex zero of $q_{a(s)}$, then $u/s$ is a zero of $q_a$. Hence $u/s$ is real, and so is $u$.

## Sources

- Krzysztof Kurdyka and Laurentiu Paunescu, *Nuij type pencils of hyperbolic polynomials*, Canadian Mathematical Bulletin **60** (2017), no. 3, 561–570. [arXiv:1504.03665v1](https://arxiv.org/abs/1504.03665v1), equation (1.2), p. 2, and the displayed coefficient formula for $q_{a(s)}$ at the end of the proof of Theorem A, p. 5.
