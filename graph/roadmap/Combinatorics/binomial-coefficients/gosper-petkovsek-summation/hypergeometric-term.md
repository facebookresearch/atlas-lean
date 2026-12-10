# Hypergeometric term and term similarity

A sequence $t(k)$ over a field $K$ of characteristic $0$ is a hypergeometric term when its consecutive term ratio $t(k+1)/t(k)$ agrees with a fixed rational function of $k$ away from finitely many singular indices.

Let $K$ be a field of characteristic $0$ and let $k_0 \in \mathbb{Z}$. A sequence $t : \mathbb{Z}_{\ge k_0} \to K$ is a **hypergeometric term** over $K$ if there exist polynomials $p, q \in K[k]$ with $q \neq 0$ and an integer threshold $N_0 \ge k_0$ such that for every integer $k \ge N_0$,

$$
q(k)\, t(k + 1) = p(k)\, t(k)
$$

with $q(k) \neq 0$; whenever $t(k) \neq 0$ for all $k \ge N_0$, this expresses the consecutive term ratio as the rational function $r(k) = t(k + 1)/t(k) = p(k)/q(k) \in K(k)$. The identically zero sequence is included as the trivial hypergeometric term.

Two nonzero hypergeometric terms $s$ and $t$ over $K$ are **similar** if there exists a nonzero rational function $R(k) \in K(k)$ such that $s(k) = R(k)\, t(k)$ holds for all sufficiently large integers $k$ away from the poles of $R$.

## Remarks

The coefficients of generalized hypergeometric series, such as those on [Generalized hypergeometric coefficient](../../../Analysis/special-functions/hypergeometric-functions/generalized-hypergeometric-series/generalized-hypergeometric-coefficient.md), provide the standard examples of univariate hypergeometric terms.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. W. Gosper, "Decision procedure for indefinite hypergeometric summation," *Proc. Natl. Acad. Sci. USA* 75 (1978), 40–42, <https://doi.org/10.1073/pnas.75.1.40>.
- M. Petkovšek, H. S. Wilf, and D. Zeilberger, *A = B*, A K Peters (1996), Chapter 3 and Chapter 5 (§5.1–§5.2), <https://www2.math.upenn.edu/~wilf/AeqB.html>.
- M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer (2011), Chapter 5, <https://doi.org/10.1007/978-3-7091-0445-3>.
