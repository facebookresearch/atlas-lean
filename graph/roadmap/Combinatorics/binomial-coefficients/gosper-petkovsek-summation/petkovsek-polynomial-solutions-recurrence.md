# Degree bound for polynomial solutions of linear recurrences

Any nonzero polynomial solution $y \in K[n]$ of a homogeneous linear difference equation $L y = 0$ has degree equal to a nonnegative integer root of the indicial polynomial of $L$, reducing polynomial-solution search to finite-dimensional linear algebra.

Let $K$ be a field of characteristic $0$ and let $L = \sum_{i=0}^{d} p_i(n)\, S_n^i$ be a nonzero linear difference operator over $K[n]$. Write $L$ in forward-difference form

$$
L = \sum_{j=0}^{d} q_j(n)\, \Delta_n^j, \qquad q_j(n) = \sum_{i=j}^{d} \binom{i}{j} p_i(n),
$$

and let $b = \max_{0 \le j \le d} (\deg q_j - j) \in \mathbb{Z}$ (finite because $L \neq 0$). Let $I_L(m) \in K[m]$ be the indicial polynomial

$$
I_L(m) = \sum_{\deg q_j - j = b} \operatorname{lc}(q_j)\, m(m - 1)\cdots(m - j + 1).
$$

If $y \in K[n] \setminus \{0\}$ has degree $m = \deg y \ge 0$ and satisfies $L(y) = 0$, then for every $j \ge 0$ the polynomial $\Delta_n^j y$ has leading term $\operatorname{lc}(y)\, m^{\underline{j}}\, n^{m - j}$ (for $j \le m$) or vanishes (for $j > m$), so the coefficient of $n^{m + b}$ in $L(y)(n)$ equals $\operatorname{lc}(y)\, I_L(m) = 0$. Since $\operatorname{lc}(y) \neq 0$, $m$ must be a nonnegative integer root of $I_L$. Consequently, if $I_L$ has no nonnegative integer root then $L(y) = 0$ has only the trivial polynomial solution $y = 0$; otherwise every nonzero polynomial solution has degree at most $D = \max\{m \in \mathbb{N} : I_L(m) = 0\}$, and the space of polynomial solutions is the kernel of a finite linear system over $K$ in the $D + 1$ coefficients of $y$.

## Depends on

- [Linear difference operator with polynomial coefficients](linear-difference-operator.md)

## Proof depends on

- [Linear difference operator with polynomial coefficients](linear-difference-operator.md)

## Sources

- M. Petkovšek, "Hypergeometric solutions of linear recurrences with polynomial coefficients," *J. Symbolic Comput.* 14 (1992), 243–264 (§3, Algorithm Poly), <https://doi.org/10.1016/0747-7171(92)90038-6>.
- M. Petkovšek, H. S. Wilf, and D. Zeilberger, *A = B*, A K Peters (1996), Chapter 8 (§8.3), <https://www2.math.upenn.edu/~wilf/AeqB.html>.
- M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer (2011), Chapter 7 (§7.4), <https://doi.org/10.1007/978-3-7091-0445-3>.
