# The signed resultant identity for the zero–one lift

For the odd degree $n$ and integer lift $F$ with the allowed exponents, let $F'$ be its formal derivative and put $G=n(nF-XF')$. With $R$ denoting the polynomial resultant (the first polynomial here is monic),

$$n^n\operatorname{disc}(F)=(-1)^{n(n-1)/2}R(F,G).$$

## Depends on

- [The allowed exponents and the zero–one lift](allowed-exponents.md)
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [The allowed exponents and the zero–one lift](allowed-exponents.md)

## Expansion

Use the signed resultant with the formal derivative. Since the constant coefficient is one, the factor $-X$ has resultant one with $F$; adding $nF$ to $-XF′$ does not alter that resultant. Scaling its second input by $n$ supplies $n^n$.

## Related results

- [Evaluation at the roots of a split polynomial computes the resultant](https://github.com/facebookresearch/atlas-lean/blob/fb5cd82b1e7562c5fc6af61cfa2b13f9286db6ea/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-product-of-evaluations.md)
- [Resultant as a Sylvester determinant](https://github.com/facebookresearch/atlas-lean/blob/fb5cd82b1e7562c5fc6af61cfa2b13f9286db6ea/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-as-a-sylvester-determinant.md)

## Sources

- A. W. Bluher, [*A Swan-like Theorem*](https://arxiv.org/pdf/math/0406538v2), Finite Fields and Their Applications 12 (2006), 128–138; arXiv:math/0406538v2, §2, pp. 2–3, for the monic discriminant and resultant conventions; §3, immediately after (3), p. 3, for this identity.
