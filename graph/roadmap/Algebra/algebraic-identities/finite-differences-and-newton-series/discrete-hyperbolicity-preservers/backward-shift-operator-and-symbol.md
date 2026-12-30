# A sum of backward shifts and its symbol

Let $k$ be a nonnegative integer and $a=(a_0,\ldots,a_k)$ a list of real numbers with $a_k\ne 0$. The constant-coefficient finite difference operator with these weights and its **symbol** are the pair $T_a:\mathbb R[x]\to\mathbb R[x]$ and $Q_a\in\mathbb R[t]$ given by

$$
(T_a p)(x)=\sum_{j=0}^k a_j p(x-j),\qquad Q_a(t)=\sum_{j=0}^k a_j t^j.
$$

The index $j$ counts unit backward shifts. The term with $j=0$ uses $p$ itself. For $k=0$ the pair is scalar multiplication by $a_0$ and the constant symbol $a_0$.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Substitution of one univariate polynomial into another](../../../polynomials/univariate-polynomial-arithmetic/functional-decomposition-of-polynomials/composition.md): substitute $x-j$ into $p$.

## Sources

- P. Lakatos, [Zbl 1353.26012](https://zbmath.org/6629328), review of Brändén, Krasikov and Shapiro, paragraph 5 (not read; unverified), for the shift coefficients and the corresponding polynomial.
- Brändén, Krasikov and Shapiro, [arXiv:1204.2963v2](https://arxiv.org/pdf/1204.2963v2#page=2), §1, (1) and the order convention on p. 2, then (2) and the symbol in Theorem 3 on p. 3.
- P. Brändén, I. Krasikov and B. Shapiro, [*Elements of Pólya-Schur theory in the finite difference setting*](https://doi.org/10.1090/proc/13115), *Proc. Amer. Math. Soc.* **144** (2016), no. 11, 4831–4843 (not read; unverified).
