# Inhomogeneous recurrences from finite-range creative telescoping

Summing a creative telescoping identity $L(n, S_n) F(n, k) = G(n, k+1) - G(n, k)$ over a finite range $A(n) \le k \le B(n)$ produces an exact inhomogeneous recurrence for $S(n) = \sum_{k=A(n)}^{B(n)} F(n, k)$ with explicit boundary terms.

Let $K$ be a field of characteristic $0$, let $(L, G)$ be a creative telescoping pair of order $I$ for $F(n, k)$ with $L(n, S_n) = \sum_{i=0}^{I} a_i(n) S_n^i$, and let $A, B : \mathbb{N} \to \mathbb{Z}$ be integer-valued summation limits with $A(n) \le B(n)$ for all $n \ge 0$. Assume $F(n + i, k)$ and $G(n, k)$ are well-defined for all $n \ge 0$, $0 \le i \le I$, and $k$ in the finite interval covering $[A(n), B(n) + 1]$ and $\bigcup_{i=0}^{I} [A(n + i), B(n + i)]$. Define $S(n) = \sum_{k=A(n)}^{B(n)} F(n, k)$.

Summing $\sum_{i=0}^{I} a_i(n)\, F(n + i, k) = G(n, k + 1) - G(n, k)$ over $A(n) \le k \le B(n)$ yields

$$
\sum_{i=0}^{I} a_i(n)\, S(n + i) = G(n, B(n) + 1) - G(n, A(n)) + \sum_{i=0}^{I} a_i(n)\, E_i(n),
$$

where the index-shift boundary compensation is

$$
E_i(n) = \sum_{k \in I(n+i) \setminus I(n)} F(n + i, k) - \sum_{k \in I(n) \setminus I(n+i)} F(n + i, k), \qquad I(m) = \{k \in \mathbb{Z} : A(m) \le k \le B(m)\}.
$$

In particular, whenever $G(n, B(n) + 1) = G(n, A(n)) = 0$ and $F(n + i, k) = 0$ for every $0 \le i \le I$ and every $k$ that lies in exactly one of $I(n)$ and $I(n + i)$, every $E_i(n)$ vanishes, the right-hand side vanishes identically and $S(n)$ satisfies the homogeneous recurrence $\sum_{i=0}^{I} a_i(n)\, S(n + i) = 0$.

## Depends on

- [Creative telescoping pair (Z-pair)](creative-telescoping-pair.md)
- [Zeilberger's fast creative telescoping algorithm and termination](zeilberger-fast-creative-telescoping.md)

## Proof depends on

- [Creative telescoping pair (Z-pair)](creative-telescoping-pair.md)
- [Zeilberger's fast creative telescoping algorithm and termination](zeilberger-fast-creative-telescoping.md)

## Sources

- M. Petkovšek, H. S. Wilf, and D. Zeilberger, *A = B*, A K Peters (1996), Chapter 6 (§6.1–§6.3), <https://www2.math.upenn.edu/~wilf/AeqB.html>.
- M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer (2011), Chapter 5 (§5.5), <https://doi.org/10.1007/978-3-7091-0445-3>.
