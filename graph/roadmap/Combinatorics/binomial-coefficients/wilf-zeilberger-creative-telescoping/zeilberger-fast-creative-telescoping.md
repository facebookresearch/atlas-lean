# Zeilberger's fast creative telescoping algorithm and termination

Every proper hypergeometric term $F(n, k)$ admits a creative telescoping pair $(L, G)$ of bounded order $I \le I^*$, and parameterized Gosper summation computes the telescoper $L(n, S_n)$ and rational certificate $R(n, k)$ in finitely many linear-algebra steps.

Let $K$ be a field of characteristic $0$ and let $F(n, k)$ be a proper hypergeometric term over $K$ that is not identically zero. Then:

1. **Existence and order bound:** There exists an integer $I \le I^*$ (where $I^* = \sum_{s=1}^u |b_s| + \sum_{s=1}^v |v_s|$ is the $n$-shift bound from Sister Celine's theorem) and a creative telescoping pair $(L, G)$ of order $I$ for $F$ with $L(n, S_n) = \sum_{i=0}^{I} a_i(n)\, S_n^i \neq 0$, $a_i \in K[n]$, and $G(n, k) = R(n, k)\, F(n, k)$ ($R \in K(n, k)$). Indeed, take a Sister Celine $k$-free operator $P(n, S_n, S_k)$ of $n$-order at most $I^*$ annihilating $F$ and factor out the maximal power of $S_k - 1$: $P(n, S_n, S_k) = (S_k - 1)^m Q(n, S_n, S_k)$ with $m \ge 0$ and $Q(n, S_n, 1) \neq 0$. Polynomial division in $S_k$ by $S_k - 1$ gives $Q(n, S_n, S_k) = Q(n, S_n, 1) + (S_k - 1)\, \tilde{Q}(n, S_n, S_k)$ with $L = Q(n, S_n, 1) \neq 0$ of order at most $I^*$. Since $\Delta_k^m (Q F) = P F = 0$ on the generic domain, $Q F$ is a polynomial in $k$ of degree strictly less than $m$ for each $n$. In case (a), $Q F \equiv 0$ (which holds automatically whenever $F(n, \cdot)$ has finite support in $k$ and $P F = 0$ on $\mathbb{Z}$, by Sister Celine's definite-sum theorem, or whenever $F$ is not a rational function of $k$), so setting $G = -\tilde{Q} F$ gives $L F = \Delta_k G$ with $G/F \in K(n, k)$. In case (b), $Q F$ is a nonzero polynomial in $k$; writing $Q F = \rho(n, k)\, F$ with $\rho \in K(n, k) \setminus \{0\}$ shows that its $k$-shift ratio lies in $K(n, k)$, so $Q F(n, k) = c(n)\, \tilde{p}(n, k)$ for a nonzero $c(n)$ and a monic polynomial $\tilde{p} \in K(n)[k]$ (by uniqueness of the $1$-dimensional polynomial solution space of that $k$-shift ratio over $K(n)$). Choosing a polynomial antidifference $\tilde{H} \in K(n)[k]$ with $\Delta_k \tilde{H} = \tilde{p}$ and setting $H = c(n)\, \tilde{H} = (\tilde{H}/\tilde{p})\, \rho F$ yields $L F = \Delta_k(H - \tilde{Q} F)$ with rational certificate $R = (\tilde{H}/\tilde{p})\rho - (\tilde{Q} F)/F \in K(n, k)$.
2. **Parameterized Gosper algorithm:** For each trial order $I = 0, 1, 2, \dots$, form the ansatz $\tilde{F}(n, k) = \sum_{i=0}^{I} a_i(n)\, F(n + i, k)$ with undetermined parameters $a_0(n), \dots, a_I(n) \in K(n)$. Because $F(n + i, k)/F(n, k) \in K(n, k)$, the Gosper–Petkovšek normal form of $\tilde{F}$ in $k$ depends on $a_0, \dots, a_I$ only linearly through $c(k) = \sum_{i=0}^{I} a_i(n)\, c_i(n, k)$. Applying Gosper's degree bound reduces $a(k) y(k + 1) - b(k - 1) y(k) = \sum_{i=0}^{I} a_i(n) c_i(n, k)$ to a homogeneous linear system over $K(n)$ in the coefficients of $y(k)$ and $a_0(n), \dots, a_I(n)$. By (1), this system has a nontrivial solution at some minimal order $I \le I^*$, certifying $L(n, S_n) F(n, k) = G(n, k + 1) - G(n, k)$.

## Depends on

- [Gosper's decision theorem for indefinite hypergeometric summation](../gosper-petkovsek-summation/gosper-decision-theorem.md)
- [Sister Celine's theorem on k-free recurrences for proper hypergeometric terms](sister-celine-k-free-recurrence-existence.md)
- [Creative telescoping pair (Z-pair)](creative-telescoping-pair.md)

## Proof depends on

- [Gosper's decision theorem for indefinite hypergeometric summation](../gosper-petkovsek-summation/gosper-decision-theorem.md)
- [Sister Celine's theorem on k-free recurrences for proper hypergeometric terms](sister-celine-k-free-recurrence-existence.md)
- [Sister Celine's recurrence theorem for definite hypergeometric sums](sister-celine-definite-sum-recurrence.md)
- [Creative telescoping pair (Z-pair)](creative-telescoping-pair.md)

## Sources

- D. Zeilberger, "The method of creative telescoping," *J. Symbolic Comput.* 11 (1991), 195–204, <https://doi.org/10.1016/S0747-7171(08)80044-2>.
- H. S. Wilf and D. Zeilberger, "An algorithmic proof theory for hypergeometric (ordinary and '$q$') multisum/integral identities," *Invent. Math.* 108 (1992), 575–633 (§3–§4), <https://doi.org/10.1007/BF02100618>.
- M. Petkovšek, H. S. Wilf, and D. Zeilberger, *A = B*, A K Peters (1996), Chapter 6 (§6.2, Theorem 6.2.1), <https://www2.math.upenn.edu/~wilf/AeqB.html>.
