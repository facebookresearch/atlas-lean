# Finite-support Wilf–Zeilberger telescoping theorem

If $(F, G)$ is a Wilf–Zeilberger pair on $\mathbb{N} \times \mathbb{Z}$ with finite support in $k$ for each $n$, then the sum $S(n) = \sum_{k \in \mathbb{Z}} F(n, k)$ is constant for all $n \ge 0$ and equals $S(0)$.

Let $K$ be a field of characteristic $0$, and let $(F, G)$ be a Wilf–Zeilberger pair on $\mathbb{N} \times \mathbb{Z}$ with values in $K$. Assume the **finite-support (natural boundary)** hypothesis: for every integer $n \ge 0$, there exist integers $a_n \le b_n$ such that $F(n, k) = 0$ and $G(n, k) = 0$ for all $k < a_n$ and all $k > b_n$. Define the finite sum

$$
S(n) = \sum_{k \in \mathbb{Z}} F(n, k), \qquad n \in \mathbb{N}.
$$

Then for every integer $n \ge 0$, letting $A = \min(a_n, a_{n+1})$ and $B = \max(b_n, b_{n+1})$ (so $A - 1 < a_n$ and $B + 1 > b_n$, ensuring $G(n, A - 1) = G(n, B + 1) = 0$ and $F(n, A - 1) = F(n + 1, A - 1) = 0$), summing the WZ equation $F(n + 1, k) - F(n, k) = G(n, k + 1) - G(n, k)$ over $A - 1 \le k \le B$ telescopes to

$$
S(n + 1) - S(n) = \sum_{k=A - 1}^{B} \bigl(G(n, k + 1) - G(n, k)\bigr) = G(n, B + 1) - G(n, A - 1) = 0 - 0 = 0.
$$

By induction on $n$, $S(n) = S(0)$ for all $n \ge 0$. In particular, if $F(n, k) = f(n, k) / \operatorname{RHS}(n)$ for a nonzero target $\operatorname{RHS}(n)$ and $S(0) = 1$, then $\sum_{k \in \mathbb{Z}} f(n, k) = \operatorname{RHS}(n)$ holds for all $n \ge 0$.

## Depends on

- [Wilf–Zeilberger pair and rational certificate](wilf-zeilberger-pair.md)

## Proof depends on

- [Wilf–Zeilberger pair and rational certificate](wilf-zeilberger-pair.md)

## Sources

- H. S. Wilf and D. Zeilberger, "Rational functions certify combinatorial identities," *J. Amer. Math. Soc.* 3 (1990), 147–158 (§2, Theorem A) (not read; unverified), <https://doi.org/10.1090/S0894-0347-1990-1007910-7>. The labels are those of the authors' copy of 25 January 1989, <https://sites.math.rutgers.edu/~zeilberg/mamarim/mamarimPDF/rational.pdf>.
- M. Petkovšek, H. S. Wilf, and D. Zeilberger, *A = B*, A K Peters (1996), Chapter 7 (Theorem 7.1.1, §7.1), <https://www2.math.upenn.edu/~wilf/AeqB.html>.
