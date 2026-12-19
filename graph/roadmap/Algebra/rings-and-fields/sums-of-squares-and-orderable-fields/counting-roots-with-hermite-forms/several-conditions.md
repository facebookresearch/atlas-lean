# Counting roots satisfying several strict sign conditions

Let $R$ be a real closed field, ordered so that its nonnegative elements are exactly its squares, and let $f\in R[X]$ monic. Given $m\ge0$ and weights $g_1,\ldots,g_m\in R[X]$, the number of **distinct** roots $x\in R$ of $f$ for which $g_j(x)>0$ for every $j$ is

$$\frac{1}{2^m}\sum_{e\in\{1,2\}^m}\operatorname{sg} H\!\left(f,\prod_{j=1}^m g_j^{e_j}\right).$$

The exponents range over $1$ and $2$, not $0$ and $1$. An equality $g_j(x)=0$ fails the strict test. With no weights the sum has a single term and the weight is the empty product $1$.

## Depends on

- [The Hermite form of a monic polynomial with a weight](weighted-form.md)
- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)
- [Real closed field](../../../../FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/squares-and-powers-in-real-closed-fields/real-closed-field.md)
- [In an ordered real closed field the nonnegative elements are the squares](../../../../FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/squares-and-powers-in-real-closed-fields/nonnegative-squares.md)

## Proof depends on

- [Rank and signature count roots with a nonvanishing weight](one-condition.md)

For a real value $a$, the sum of its sign and the square of its sign is two if $a>0$ and zero otherwise. The sum over exponent choices factors into one such test for each weight.

## Expansion

Use Schweighofer’s sum of signatures and the pointwise sign identity in the proof of Corollary 1.6.7, pp. 27–28.

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), lecture notes, arXiv:2205.04211v1, §1.6, Corollary 1.6.7, printed p. 27, and its sign computation on p. 28.
