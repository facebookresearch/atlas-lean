# Adjoining a smallest or largest root magnitude

Suppose $Q$ is a real polynomial with positive leading coefficient, all coefficients nonzero and all roots real, of both signs, with pairwise distinct absolute values. Let $w$ be its word of signs ordered by increasing root magnitude. For sufficiently small $\varepsilon>0$, the following products have the indicated words:

- $(x-\varepsilon)Q$ has $Pw$, and $(x+\varepsilon)Q$ has $Nw$.
- $(\varepsilon x-1)Q$ has $wP$, and $(1+\varepsilon x)Q$ has $wN$.

On the first line the new root has modulus $\varepsilon$; on the second it has modulus $1/\varepsilon$. All leading coefficients remain positive. The parameter is chosen sufficiently small at each successive insertion, rather than fixed for every step.

## Depends on

- [Reading coefficient signs and root signs in their respective orders](two-words.md)

## Proof depends on

- [Reconstructing a polynomial from a fixed-width coefficient list](../../../../ComputerScience/algebraic-and-numerical-algorithms/binary-polynomial-arithmetic-on-bitvectors/of-coeff-list-of-fn-coeff.md)
- [Coefficient recurrence for multiplication by a linear polynomial](../../../polynomials/coefficients-of-products-with-linear-factors/get-d-mul-linear-coeff-list.md)
- [Coefficient-list multiplication agrees with polynomial multiplication](../../../polynomials/coefficients-of-products-with-linear-factors/of-coeff-list-mul-linear-coeff-list.md)
- [Evaluating a product after mapping coefficients](../../../polynomials/reciprocal-0-1-polynomials/littlewood-divisors-with-newman-multiples/evaluation-of-a-product-with-mapped-coefficients.md)
- [A polynomial over an integral domain has at most as many roots as its degree](../../card-roots-le-degree.md)

## Sources

- Vladimir P. Kostov, *Hyperbolic polynomials and rigid orders of moduli*, Publ. Math. Debrecen 100 (2022), 119–128; preprint version [*Hyperbolic polynomials and rigid moduli orders*](https://arxiv.org/pdf/2008.11415v1), arXiv:2008.11415v1, §1, Remark 1, p. 2, and its use in §3, proof of Theorem 1(1), p. 5.
