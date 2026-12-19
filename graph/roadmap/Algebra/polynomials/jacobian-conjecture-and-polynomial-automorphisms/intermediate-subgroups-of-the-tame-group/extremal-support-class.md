# The polynomial support class for the conjugate swap

Let $K$ be a field and $F\in K[x,y,z]$. The support of $F$ is the set of triples $(i,j,k)$ of nonnegative integers for which the coefficient of $x^iy^jz^k$ is nonzero.

For integers $m\ge 1$ and $n\ge 0$, define $\mathcal P^*_{m,n}$ to consist of the nonzero $F$ for which each support triple satisfies

$$
4i+j\le 4m,\qquad 4i+k\le 4m+n,\qquad 8i+2j+k\le 8m+n,
$$

and the support has these two lexicographic maxima, written in the original $(i,j,k)$ coordinates:

- $(0,4m,n)$ when comparing $j$ first, then $k$, then $i$;
- $(0,2m,4m+n)$ when comparing $k$ first, then $i$, then $j$.

Write $\mathcal P^*$ for the union of these classes over all such $m,n$.

## Depends on

- [Fields](../../../rings-and-fields/field.md)
- [Multivariate polynomials](../../multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md)

## Sources

- Eric Edo and Drew Lewis, [*The affine automorphism group of $\mathbb A^3$ is not a maximal subgroup of the tame automorphism group*](https://doi.org/10.1307/mmj/1441116658), *Michigan Math. J.* **64** (2015), no. 3, 555–568 (not read; unverified). In [arXiv:1410.0901v1](https://arxiv.org/pdf/1410.0901v1), the version read: §2.1, pp. 3–4, and §3.1, p. 5.
