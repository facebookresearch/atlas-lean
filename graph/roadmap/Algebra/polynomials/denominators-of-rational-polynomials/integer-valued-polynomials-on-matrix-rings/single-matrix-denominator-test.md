# Testing a single matrix value modulo the denominator

**Lemma (Peruginelli, §2, equation (1)).** Let $D$ be an integral domain with fraction field $K$, let $n\ge 1$, and let $M\in M_n(D)$. Write $f=g/d\in K[X]$ with $g\in D[X]$ and $0\ne d\in D$. Let $\bar g\in (D/dD)[X]$ and $\bar M\in M_n(D/dD)$ be obtained by reducing the coefficients of $g$ and the entries of $M$ modulo $dD$, respectively. Then

$$f(M)\in M_n(D)\quad\Longleftrightarrow\quad \bar g(\bar M)=0.$$

The equation on the right is a scalar polynomial evaluation in the matrix ring $M_n(D/dD)$, with zero denoting the zero matrix.

## Depends on

- [Scalar polynomials taking integral matrix values](matrix-values.md)

## Sources

- G. Peruginelli, [*Integer-valued polynomials over matrices and divided differences*](https://doi.org/10.1007/s00605-013-0519-9), Monatsh. Math. 173 (2014), 559–571, §2, equation (1), p. 561 (arXiv:1301.6332v3, p. 3).
