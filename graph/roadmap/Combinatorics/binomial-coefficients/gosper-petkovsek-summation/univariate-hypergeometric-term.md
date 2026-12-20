# Hypergeometric term

Let $K$ be a field of characteristic zero and $k_0$ an integer. A sequence $t : \mathbb{Z}_{\ge k_0} \to K$ is a **hypergeometric term** if there are polynomials $p,q \in K[X]$ with $q \ne 0$ and an integer $N \ge k_0$ such that every integer $k \ge N$ satisfies

$$
q(k) \ne 0 \qquad\text{and}\qquad q(k)\,t(k+1) = p(k)\,t(k).
$$

At indices $k \ge N$ with $t(k) \ne 0$, the ratio $t(k+1)/t(k)$ is $p(k)/q(k)$. The recurrence also allows zeros, including the identically zero sequence.

See also [Similarity of hypergeometric terms](hypergeometric-term-similarity.md) and [Generalized hypergeometric coefficient](../../../Analysis/special-functions/hypergeometric-functions/generalized-hypergeometric-series/generalized-hypergeometric-coefficient.md).

## Remarks

The coefficients of generalized hypergeometric series, such as those on [Generalized hypergeometric coefficient](../../../Analysis/special-functions/hypergeometric-functions/generalized-hypergeometric-series/generalized-hypergeometric-coefficient.md), provide the standard examples of univariate hypergeometric terms.

## Sources

- R. W. Gosper, "Decision procedure for indefinite hypergeometric summation," *Proc. Natl. Acad. Sci. USA* 75 (1978), 40–42, <https://doi.org/10.1073/pnas.75.1.40>.
- M. Petkovšek, H. S. Wilf, and D. Zeilberger, *A = B*, A K Peters (1996), Chapter 3 and Chapter 5 (§5.1–§5.2), <https://www2.math.upenn.edu/~wilf/AeqB.html>.
- M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer (2011), Chapter 5, <https://doi.org/10.1007/978-3-7091-0445-3>.
