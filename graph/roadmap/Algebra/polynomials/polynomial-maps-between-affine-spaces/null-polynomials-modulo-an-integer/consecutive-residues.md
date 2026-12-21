# Vanishing on consecutive residues annihilates every coefficient after factorial scaling

Fix an integer $n\geq2$ and write $R=\mathbb Z/n\mathbb Z$. Let $r\geq0$ and $f(X)=\sum_{i=0}^r a_iX^i\in R[X]$. If $f$ vanishes at the residue classes of $u,u+1,\ldots,u+r$ for an integer $u$, then

$$r!\,a_i=0\quad\text{in }R\quad(0\leq i\leq r).$$

In particular this necessary condition holds for a null polynomial. The factorial is the one for the degree bound $r$, also on coefficients below degree $r$.

## Depends on

- [Polynomial functions and null polynomials on a residue ring](polynomial-functions.md)
- [Evaluation of a regular function at a point](../aeval.md)

## Proof depends on

- [Evaluation of a regular function at a point](../aeval.md)
- [Coefficients of a product of affine linear polynomials](../../coefficients-of-products-with-linear-factors/prod-c-add-x-mul-c-coeff.md)

## Expansion

The proof needs the polynomial products omitting one of the consecutive integer nodes and the resulting integer matrix identity that recovers each coefficient multiplied by $r!$. It does not require division by $r!$ in the residue ring.

## Sources

- E. Specker, N. Hungerbühler and M. Wasem, [*The ring of polyfunctions over ℤ/nℤ*](https://arxiv.org/pdf/2106.11788v2), Comm. Algebra 51 (2023), 116–134; arXiv:2106.11788v2, §2.1, Theorem 5 and proof, p. 6, with the scaled matrix criterion in Lemma 4, pp. 5–6.
