# Similar hypergeometric terms

This page defines when two nonzero hypergeometric terms over the same field count as similar. Hypergeometric summation algorithms use this relation to compare their summands.

Let $K$ be a field of characteristic $0$. Write $K[k]$ for the ring of polynomials in the variable $k$ over $K$, and $K(k)$ for the field of rational functions in $k$ over $K$. A hypergeometric term over $K$, as defined on [Hypergeometric term over a field](hypergeometric-term-over-a-field.md), is a sequence $t : \mathbb{Z}_{\ge k_0} \to K$, for some $k_0 \in \mathbb{Z}$, for which there exist polynomials $p, q \in K[k]$ with $q \neq 0$ and an integer threshold $N_0 \ge k_0$ such that $q(k)\, t(k + 1) = p(k)\, t(k)$ with $q(k) \neq 0$ for every integer $k \ge N_0$. Such a term is nonzero when it is not the identically zero sequence. A pole of a rational function $R(k) \in K(k)$ is a value of $k$ at which the denominator of $R$, written in lowest terms, vanishes.

**Definition.** Two nonzero hypergeometric terms $s$ and $t$ over $K$ are **similar** if there exists a nonzero rational function $R(k) \in K(k)$ such that $s(k) = R(k)\, t(k)$ holds for all sufficiently large integers $k$ away from the poles of $R$.

## Depends on

- [Hypergeometric term over a field](hypergeometric-term-over-a-field.md)

## Proof depends on

None.

## Sources

- M. Petkovšek, H. S. Wilf, and D. Zeilberger, *A = B*, A K Peters (1996), §5.2, <https://www2.math.upenn.edu/~wilf/AeqB.html>.
- M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer (2011), Chapter 5, <https://doi.org/10.1007/978-3-7091-0445-3>.
