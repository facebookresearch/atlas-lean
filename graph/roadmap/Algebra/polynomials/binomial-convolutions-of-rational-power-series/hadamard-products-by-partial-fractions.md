# Computing a rational Hadamard product by partial fractions

Let $F$ be a field, and let $A(x)=\sum_{n\ge0}a_nx^n$ and $B(x)=\sum_{n\ge0}b_nx^n$ be proper rational power series over $F$. Here each series is the expansion at zero of a quotient $P/Q$ in which $Q(0)\ne0$ and $\deg P<\deg Q$, with $\deg 0=-\infty$. Their Hadamard product multiplies coefficients of the same degree: $(A*B)(x)=\sum_{n\ge0}a_nb_nx^n$.

Regard $A(t)B(x/t)$ as a rational function of $t$ over $F(x)$. It has a partial fraction decomposition

$$A(t)B(x/t)=U(x,t)+V(x,t)$$

with the following separation of powers in $F((t))((x))$. This is the field of Laurent series in **$x$** whose coefficients are Laurent series in **$t$**. In each $x$-coefficient of $U$, every $t$-exponent that occurs is nonnegative. In each $x$-coefficient of $V$, every $t$-exponent that occurs is strictly negative. The Hadamard product is therefore

$$(A*B)(x)=U(x,0).$$

The substitution $t=0$ is made in $U$ alone: it selects the constant coefficient in $t$ from each coefficient in $x$.

## Depends on

- [Hadamard products of rational series](hadamard-product-rational.md), for the definitions of the coefficientwise product and of a proper rational power series, not for the partial fraction assertion.
- [Polynomials in one variable over a semiring](../univariate-polynomial-arithmetic/polynomial-ring.md), here over $F(x)$ with polynomial variable $t$.

## Proof depends on

- [Bézout’s identity for a greatest common divisor](../../../RingTheory/factorization-domains/euclidean-domains/bezout.md), for separating the coprime polynomial denominators over $F(x)$.
- [Double coefficients of a diagonal Laurent series](../../../RingTheory/formal-power-series/hahn-series/diagonal-laurent-coefficient-hahn-series/coeff-coeff-diagonal-laurent-series.md), for the exponents of $B(x/t)$: its term of outer degree $n$ has inner degree $-n$.

## Expansion

Supply coprimality of $D_A(t)$ and $t^{\deg D_B}D_B(x/t)$ for denominators $D_A,D_B$ of the two inputs. Use the two-denominator partial fraction decomposition with degree-bounded numerators. The remaining inputs are the support bounds for its two terms in the indicated Laurent field and extraction of the coefficient of $t^0$.

## Related results

- [Resultant identity for pairwise products](prod-one-sub-mul-eq-resultant.md) gives the denominator calculation in Theorem 14, rather than the extraction of the product from $U$.
- [Hadamard product as a paired diagonal](https://github.com/facebookresearch/atlas-lean/blob/edca7e1075053685d554df9b2367d30b71ecaa25/graph/roadmap/Combinatorics/elementary-enumeration/analytic-combinatorics/diagonals-amoebas-and-minimal-points/formal-diagonals/hadamard-product-as-paired-diagonal.md) explains the matching of indices without the partial fraction decomposition.
- [Partial fractions for two coprime monic denominators](https://github.com/facebookresearch/atlas-lean/blob/3add838d4497a5f4cf157e4dbb5f1496dfafbe25/graph/roadmap/Algebra/polynomials/partial-fraction-decomposition/two-coprime-denominators.md) gives the algebraic decomposition after making the denominators monic; it does not assert the Laurent support bounds.
- [Formal Laurent series](https://github.com/facebookresearch/atlas-lean/blob/50f5a611b6f9e4034bc8baf61219a0a4347c5a05/graph/roadmap/RingTheory/formal-power-series/hahn-series/formal-laurent-series-basics/bounded-below-coefficients.md) describes the one-variable coefficient field used before expanding in $x$.

## Sources

- Ira M. Gessel and Ishan Kar, [*Binomial Convolutions for Rational Power Series*](https://cs.uwaterloo.ca/journals/JIS/VOL27/Gessel/gessel7.pdf), *Journal of Integer Sequences* **27** (2024), Article 24.1.3, Theorem 15, printed p. 23, proof p. 24.
