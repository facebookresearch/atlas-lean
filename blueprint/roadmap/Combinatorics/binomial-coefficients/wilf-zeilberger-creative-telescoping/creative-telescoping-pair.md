# Creative telescoping pair (Z-pair)

A creative telescoping pair (Z-pair) of order $I$ for a hypergeometric term $F(n, k)$ consists of a nonzero $k$-free shift operator $L(n, S_n) = \sum_{i=0}^I a_i(n) S_n^i$ and a hypergeometric mate $G(n, k) = R(n, k) F(n, k)$ satisfying $L(n, S_n) F(n, k) = G(n, k+1) - G(n, k)$.

Let $K$ be a field of characteristic $0$ and let $F(n, k)$ be a bivariate hypergeometric term over $K$. A **creative telescoping pair** (or **Z-pair**) of order $I \in \mathbb{N}$ for $F$ consists of:

1. A nonzero linear difference operator $L(n, S_n) = \sum_{i=0}^{I} a_i(n)\, S_n^i$ with $a_0, \dots, a_I \in K[n]$ not all zero (the **telescoper**);
2. A hypergeometric term $G(n, k)$ with rational certificate $R(n, k) \in K(n, k)$ such that $G(n, k) = R(n, k)\, F(n, k)$ wherever the denominator of $R(n, k)$ does not vanish, extended across removable boundary singularities where $F(n, k) = 0$;

such that for all $n \ge 0$ and all $k \in \mathbb{Z}$ on the domain of definition,

$$
\sum_{i=0}^{I} a_i(n)\, F(n + i, k) = G(n, k + 1) - G(n, k).
$$

A Wilf–Zeilberger pair $(F, G)$ is the normalized first-order special case $I = 1$ with $L(n, S_n) = S_n - 1$ (so $a_1(n) = 1$, $a_0(n) = -1$).

## Depends on

- [Hypergeometric term over a field](../gosper-petkovsek-summation/hypergeometric-term-over-a-field.md)
- [Similar hypergeometric terms](../gosper-petkovsek-summation/similar-hypergeometric-terms.md)
- [Linear difference operator with polynomial coefficients](../gosper-petkovsek-summation/linear-difference-operator.md)
- [Wilf–Zeilberger pair and rational certificate](wilf-zeilberger-pair.md)

## Proof depends on

- [Hypergeometric term over a field](../gosper-petkovsek-summation/hypergeometric-term-over-a-field.md)
- [Similar hypergeometric terms](../gosper-petkovsek-summation/similar-hypergeometric-terms.md)
- [Linear difference operator with polynomial coefficients](../gosper-petkovsek-summation/linear-difference-operator.md)
- [Wilf–Zeilberger pair and rational certificate](wilf-zeilberger-pair.md)

## Sources

- D. Zeilberger, "The method of creative telescoping," *J. Symbolic Comput.* 11 (1991), 195–204, <https://doi.org/10.1016/S0747-7171(08)80044-2>.
- M. Petkovšek, H. S. Wilf, and D. Zeilberger, *A = B*, A K Peters (1996), Chapter 6 (§6.1–§6.2), <https://www2.math.upenn.edu/~wilf/AeqB.html>.
