# Petkovšek's Hyper algorithm for hypergeometric recurrence solutions

Every nonzero hypergeometric solution of a homogeneous linear recurrence $\sum_{i=0}^d p_i(n) y(n+i) = 0$ over $K[n]$ has Gosper–Petkovšek normal form constrained to finitely many monic divisor pairs $(a, b)$ and roots $Z$, making hypergeometric solvability decidable.

Let $K$ be a field of characteristic $0$ (with algebraic closure $\overline{K}$), and let $L = \sum_{i=0}^{d} p_i(n)\, S_n^i$ be a linear difference operator with $p_0, \dots, p_d \in K[n]$ and $p_0 \neq 0$, $p_d \neq 0$. Suppose $y$ is a nonzero hypergeometric term over $\overline{K}$ satisfying $L(y)(n) = 0$ for all sufficiently large $n$, and let

$$
\frac{y(n + 1)}{y(n)} = Z\, \frac{a(n)}{b(n)}\, \frac{c(n + 1)}{c(n)}
$$

be the strict Gosper–Petkovšek normal form of its term ratio over $\overline{K}$, with $Z \in \overline{K}^\times$ and monic $a, b, c \in \overline{K}[n]$. Then:

1. **Factor divisibility:** $a(n) \mid p_0(n)$ and $b(n) \mid p_d(n - d + 1)$ in $\overline{K}[n]$.
2. **Induced recurrence:** Clearing denominators in $L(y)(n) / y(n) = 0$ yields the transformed homogeneous recurrence

$$
\sum_{i=0}^{d} P_i(n)\, Z^i\, c(n + i) = 0, \qquad P_i(n) = p_i(n) \prod_{j=0}^{i-1} a(n + j) \prod_{j=i}^{d-1} b(n + j).
$$

3. **Leading-ratio constraint and decidability:** Setting $M = \max_{0 \le i \le d} \deg P_i$, the scalar $Z \in \overline{K}^\times$ must be a nonzero root of the characteristic equation $\sum_{\deg P_i = M} \operatorname{lc}(P_i)\, Z^i = 0$, and $c(n) \in \overline{K}[n]$ is a nonzero polynomial solution of the resulting recurrence. Because $p_0(n)$ and $p_d(n - d + 1)$ have only finitely many monic factors and each pair $(a, b)$ yields finitely many candidate values of $Z$, checking each candidate via the polynomial-solution decision procedure decides whether $L(y) = 0$ has a nonzero hypergeometric solution (over $K$ or over $\overline{K}$, when factorization is effective).

## Depends on

- [Hypergeometric term over a field](hypergeometric-term-over-a-field.md)
- [Similar hypergeometric terms](similar-hypergeometric-terms.md)
- [Linear difference operator with polynomial coefficients](linear-difference-operator.md)
- [Gosper–Petkovšek normal form of a rational function](gosper-petkovsek-normal-form.md)
- [Degree bound for polynomial solutions of linear recurrences](petkovsek-polynomial-solutions-recurrence.md)

## Proof depends on

- [Hypergeometric term over a field](hypergeometric-term-over-a-field.md)
- [Similar hypergeometric terms](similar-hypergeometric-terms.md)
- [Linear difference operator with polynomial coefficients](linear-difference-operator.md)
- [Gosper–Petkovšek normal form of a rational function](gosper-petkovsek-normal-form.md)
- [Degree bound for polynomial solutions of linear recurrences](petkovsek-polynomial-solutions-recurrence.md)

## Sources

- M. Petkovšek, "Hypergeometric solutions of linear recurrences with polynomial coefficients," *J. Symbolic Comput.* 14 (1992), 243–264 (Theorem 4.1 and Algorithm Hyper), <https://doi.org/10.1016/0747-7171(92)90038-6>.
- M. Petkovšek, H. S. Wilf, and D. Zeilberger, *A = B*, A K Peters (1996), Chapter 8 (§8.4), <https://www2.math.upenn.edu/~wilf/AeqB.html>.
- M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer (2011), Chapter 7 (§7.4), <https://doi.org/10.1007/978-3-7091-0445-3>.
