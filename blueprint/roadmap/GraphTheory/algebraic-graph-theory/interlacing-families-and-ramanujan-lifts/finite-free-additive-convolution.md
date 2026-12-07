# Finite free additive convolution of polynomials

Let $K$ be a field and $d$ a natural number. For polynomials $p, q \in K[x]$, their *finite free additive convolution* at degree $d$ is the polynomial

$$
(p \boxplus_d q)(x) = \sum_{k=0}^{d} x^{d-k} \sum_{i + j = k} \frac{(d-i)!\,(d-j)!}{d!\,(d-k)!}\, [x^{d-i}]\,p \cdot [x^{d-j}]\,q ,
$$

where $[x^m]\,p$ is the coefficient of $x^m$ in $p$ and the division is that of $K$, with $a/0 = 0$. It is read for $p$ and $q$ of degree at most $d$, though it takes any $p$ and $q$ and uses only their coefficients of $x^0, \dots, x^d$; neither need be monic, and the operation depends on $d$, not on the degrees of $p$ and $q$.

## Remarks

Marcus, Spielman and Srivastava (Definition 1.1) define, for complex polynomials $p(x) = \sum_{i=0}^{d} (-1)^{i} a_i x^{d-i}$ and $q(x) = \sum_{i=0}^{d} (-1)^{i} b_i x^{d-i}$,

$$
(p \boxplus_d q)(x) = \sum_{k=0}^{d} (-1)^{k} x^{d-k} \sum_{i + j = k} \frac{(d-i)!\,(d-j)!}{d!\,(d-k)!}\, a_i b_j ;
$$

since $(-1)^{i + j} = (-1)^k$, this is the formula above with $[x^{d-i}]\,p = (-1)^i a_i$ and $[x^{d-j}]\,q = (-1)^j b_j$. Over a field of characteristic zero, or one in which $d!$ is nonzero, the weights are theirs.

If $p = \det(xI - A)$ and $q = \det(xI - B)$ for $d \times d$ Hermitian $A, B$, then $p \boxplus_d q = \mathbb{E}_Q\det(xI - A - QBQ^{*})$ over Haar-random unitary (or uniformly random signed permutation) $Q$: see [the Haar expectation](finite-free-additive-convolution-charpol.md) and [the signed-permutation average](finite-free-additive-convolution-charpol-2.md).

## Sources

- Adam W. Marcus, Daniel A. Spielman, Nikhil Srivastava, "Finite free convolutions of polynomials", Probability Theory and Related Fields 182 (2022); arXiv:1504.00350.
