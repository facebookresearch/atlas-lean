# Companion identity and swapped pair for Wilf–Zeilberger pairs

Summing a Wilf–Zeilberger pair $(F, G)$ over $n$ instead of $k$ yields a certified companion identity for $\sum_{n \ge 0} G(n, k)$, and exchanging the roles of $F$ and $G$ yields a swapped pair that satisfies the WZ equation with $n$ and $k$ exchanged, with certificate $1/R(n, k)$.

Let $(F, G)$ be a Wilf–Zeilberger pair on $\mathbb{N} \times \mathbb{Z}$ over $\mathbb{R}$ or $\mathbb{C}$ with rational certificate $R(n, k) = G(n, k)/F(n, k)$.

1. **Companion identity:** Fix integers $k_0 < k_1$ and suppose that for every integer $k$ with $k_0 \le k \le k_1$, the series $T(k) = \sum_{n=0}^{\infty} G(n, k)$ converges, and for every $k_0 \le k < k_1$, $\lim_{N \to \infty} F(N, k) = 0$. Summing $F(n + 1, k) - F(n, k) = G(n, k + 1) - G(n, k)$ over $0 \le n \le N - 1$ and letting $N \to \infty$ gives

$$
T(k + 1) - T(k) = -F(0, k) \qquad (k_0 \le k < k_1),
$$

and therefore $\sum_{n=0}^{\infty} G(n, k_1) - \sum_{n=0}^{\infty} G(n, k_0) = -\sum_{k=k_0}^{k_1 - 1} F(0, k)$. In particular:
   (a) If $G(n, 0) = 0$ for all $n \ge 0$ (so $T(0) = 0$), and the convergence and vanishing hypotheses hold for all $k \ge 0$, then $T(k) = -\sum_{j=0}^{k - 1} F(0, j)$ for every $k \ge 1$.
   (b) Alternatively, if the hypotheses hold for all $k \ge k_0$, $\lim_{k \to \infty} T(k) = 0$, and $\sum_{j=k_0}^{\infty} F(0, j)$ converges, then $T(k) = \sum_{j=k}^{\infty} F(0, j)$ for every $k \ge k_0$.
2. **Swapped pair:** Whenever $G(n, k)$ is nonzero on its generic domain, the swapped pair $(\tilde{F}, \tilde{G})$ defined by $\tilde{F}(k, n) = G(n, k)$ and $\tilde{G}(k, n) = F(n, k)$ satisfies $\tilde{F}(k + 1, n) - \tilde{F}(k, n) = \tilde{G}(k, n + 1) - \tilde{G}(k, n)$ with rational certificate $\tilde{R}(k, n) = 1 / R(n, k)$.

## Remarks

The source's claims beyond the statement above. The book allows any finite limit $f_k = \lim_{N \to \infty} F(N, k)$ where item 1 assumes the limit $0$, and then $T(k + 1) - T(k) = f_k - F(0, k)$ (Petkovšek, Wilf and Zeilberger, (7.1.6) on p. 124 and the proof of Theorem 7.1.1 on p. 125). Its dual pairs are a different construction from the swapped pair of item 2 (§7.3, (7.3.6) and (7.3.7), pp. 131–132).

## Depends on

- [Wilf–Zeilberger pair and rational certificate](wilf-zeilberger-pair.md)

## Proof depends on

- [Wilf–Zeilberger pair and rational certificate](wilf-zeilberger-pair.md)

## Sources

- H. S. Wilf and D. Zeilberger, "Rational functions certify combinatorial identities," *J. Amer. Math. Soc.* 3 (1990), 147–158 (§2, Theorem A, equation (6)) (not read; unverified), <https://doi.org/10.1090/S0894-0347-1990-1007910-7>. The labels are those of the authors' copy of 25 January 1989, <https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimPDF/rational.pdf>.
- M. Petkovšek, H. S. Wilf, and D. Zeilberger, *A = B*, A K Peters (1996), Chapter 7 (§7.1, Theorem 7.1.1 with (7.1.6) and (7.1.8), pp. 124–125, for the companion identity; §7.4, item 3 of the list on p. 135, for the swapped pair), <https://www2.math.upenn.edu/~wilf/AeqB.html>.
