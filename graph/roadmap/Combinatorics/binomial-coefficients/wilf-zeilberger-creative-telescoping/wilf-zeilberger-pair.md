# Wilf–Zeilberger pair and rational certificate

A Wilf–Zeilberger (WZ) pair consists of two hypergeometric terms $(F(n, k), G(n, k))$ linked by a rational certificate $R(n, k) = G(n, k)/F(n, k)$ that satisfy $F(n+1, k) - F(n, k) = G(n, k+1) - G(n, k)$.

Let $K$ be a field of characteristic $0$. A pair of functions $(F, G)$ on $\mathbb{N} \times \mathbb{Z}$ with values in $K$ is a **Wilf–Zeilberger (WZ) pair** with **rational certificate** $R \in K(n, k)$ if:

1. $F(n, k)$ and $G(n, k)$ are hypergeometric terms in both $n$ and $k$;
2. $G(n, k) = R(n, k)\, F(n, k)$ holds at every $(n, k) \in \mathbb{N} \times \mathbb{Z}$ where the denominator of $R(n, k)$ does not vanish (in particular, $G(n, k) = 0$ wherever $F(n, k) = 0$ and $R(n, k)$ is finite), while at boundary points $(n, k)$ where $F(n, k) = 0$ and $R(n, k)$ has a removable singularity cancelling poles against the factorial zeros of $F$, $G(n, k)$ takes the cancelled factorial/hypergeometric value;
3. For every integer $n \ge 0$ and every integer $k \in \mathbb{Z}$, the fundamental WZ difference identity holds:

$$
F(n + 1, k) - F(n, k) = G(n, k + 1) - G(n, k).
$$

Whenever $F(n, k) \neq 0$ and the denominators of $R(n, k)$ and $R(n, k + 1)$ are nonzero, dividing by $F(n, k)$ converts the WZ equation into the purely rational identity

$$
\frac{F(n + 1, k)}{F(n, k)} - 1 = R(n, k + 1)\, \frac{F(n, k + 1)}{F(n, k)} - R(n, k).
$$

## Depends on

- [Proper hypergeometric term](proper-hypergeometric-term.md)

## Proof depends on

- [Proper hypergeometric term](proper-hypergeometric-term.md)

## Sources

- H. S. Wilf and D. Zeilberger, "Rational functions certify combinatorial identities," *J. Amer. Math. Soc.* 3 (1990), 147–158 (§1–§2), <https://doi.org/10.1090/S0894-0347-1990-1007910-7>.
- M. Petkovšek, H. S. Wilf, and D. Zeilberger, *A = B*, A K Peters (1996), Chapter 7 (§7.1–§7.2), <https://www2.math.upenn.edu/~wilf/AeqB.html>.
