# Linear difference operator with polynomial coefficients

A univariate linear difference operator over $K[n]$ is a polynomial in the forward shift $S_n$ with coefficients in $K[n]$, acting on sequences by shifting indices and multiplying by polynomials.

Let $K$ be a field of characteristic $0$. Let $S_n$ denote the forward shift operator $(S_n u)(n) = u(n + 1)$ and $\Delta_n = S_n - 1$ the forward difference operator $(\Delta_n u)(n) = u(n + 1) - u(n)$ on sequences $u : \mathbb{N} \to K$. A **linear difference operator** of order $d \in \mathbb{N}$ with polynomial coefficients is an operator

$$
L = \sum_{i=0}^{d} p_i(n)\, S_n^i, \qquad p_0, \dots, p_d \in K[n], \quad p_d \neq 0,
$$

acting on a sequence $u$ by $(L u)(n) = \sum_{i=0}^{d} p_i(n)\, u(n + i)$. Substituting $S_n = 1 + \Delta_n$ yields the equivalent forward-difference expansion

$$
L = \sum_{j=0}^{d} q_j(n)\, \Delta_n^j, \qquad q_j(n) = \sum_{i=j}^{d} \binom{i}{j} p_i(n) \in K[n].
$$

Setting $b = \max_{0 \le j \le d} (\deg q_j - j)$ (with $\deg 0 = -\infty$), the **indicial polynomial** of $L$ at infinity is the univariate polynomial in $m$ given by $\sum_{\deg q_j - j = b} \operatorname{lc}(q_j)\, m^{\underline{j}}$, where $m^{\underline{j}} = m(m - 1)\cdots(m - j + 1)$ is the falling factorial.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Petkovšek, "Hypergeometric solutions of linear recurrences with polynomial coefficients," *J. Symbolic Comput.* 14 (1992), 243–264 (§2–§3), <https://doi.org/10.1016/0747-7171(92)90038-6>.
- M. Petkovšek, H. S. Wilf, and D. Zeilberger, *A = B*, A K Peters (1996), Chapter 8 (§8.1–§8.3), <https://www2.math.upenn.edu/~wilf/AeqB.html>.
- M. Kauers and P. Paule, *The Concrete Tetrahedron*, Springer (2011), Chapter 7 (§7.2), <https://doi.org/10.1007/978-3-7091-0445-3>.
