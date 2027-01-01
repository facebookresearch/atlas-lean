# Coefficients next to the ends of a binary Q-transform

Let $f=\sum_{i=0}^n a_iX^i$ be monic irreducible of degree $n\ge1$ over $\mathbb F_2$. If $f^Q=\sum_{j=0}^{2n}b_j X^j$, then $b_1=b_{2n-1}=a_{n-1}$.

Also, if a monic self-reciprocal polynomial of degree $2n$ is the product $g g^*$ with $g$ monic irreducible of degree $n$ and constant coefficient one, then its coefficients of degrees $1$ and $2n-1$ are both the sum, in $\mathbb F_2$, of the coefficients of $X$ and $X^{n-1}$ in $g$.

## Depends on

- [The binary Q-transform](the-binary-transform.md)
- [Four types of binary irreducible polynomials](two-coefficient-types.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [The binary Q-transform](the-binary-transform.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), for computing coefficients of a product from its coefficients.

## Expansion

In $X^n f(X+X^{-1})$, inspect the two terms next to the extreme exponents: the top power contributes exponents of the wrong parity there, and powers below $n-1$ cannot reach them. For the product, use coefficient convolution and the reversal of the two near-end positions.

## Sources

- S. Ugolini, [*Sequences of binary irreducible polynomials*](https://arxiv.org/pdf/1204.6692v2), arXiv:1204.6692v2 (1 September 2012), §3, Lemmas 3.2–3.3 and their proofs, p. 3. Published in *Discrete Mathematics* 313 (2013), 2656–2662.
