# Hypergeometric term over a field

This page fixes what it means for a sequence with values in a field of characteristic $0$ to be a hypergeometric term. Hypergeometric terms are the summands that Gosper's indefinite summation algorithm and its relatives act on.

Let $K$ be a field of characteristic $0$ and let $k_0 \in \mathbb{Z}$. Write $K[k]$ for the ring of polynomials in the variable $k$ with coefficients in $K$. Write $K(k)$ for its field of fractions, the field of rational functions in $k$ over $K$.

**Definition.** A sequence $t : \mathbb{Z}_{\ge k_0} \to K$ is a **hypergeometric term** over $K$ if there exist polynomials $p, q \in K[k]$ with $q \neq 0$ and an integer threshold $N_0 \ge k_0$ such that for every integer $k \ge N_0$,

$$
q(k)\, t(k + 1) = p(k)\, t(k)
$$

with $q(k) \neq 0$; whenever $t(k) \neq 0$ for all $k \ge N_0$, this expresses the consecutive term ratio as the rational function $r(k) = t(k + 1)/t(k) = p(k)/q(k) \in K(k)$. The identically zero sequence is included as the trivial hypergeometric term.

## Remarks

The coefficients of generalized hypergeometric series, such as those on [Generalized hypergeometric coefficient](../../../Analysis/special-functions/hypergeometric-functions/generalized-hypergeometric-series/generalized-hypergeometric-coefficient.md), provide the standard examples of univariate hypergeometric terms.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. W. Gosper, "Decision procedure for indefinite hypergeometric summation," *Proc. Natl. Acad. Sci. USA* 75 (1978), 40–42, <https://doi.org/10.1073/pnas.75.1.40>.
- M. Petkovšek, H. S. Wilf, and D. Zeilberger, *A = B*, A K Peters (1996), §5.1, <https://www2.math.upenn.edu/~wilf/AeqB.html>.
- M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer (2011), Chapter 5, <https://doi.org/10.1007/978-3-7091-0445-3>.
