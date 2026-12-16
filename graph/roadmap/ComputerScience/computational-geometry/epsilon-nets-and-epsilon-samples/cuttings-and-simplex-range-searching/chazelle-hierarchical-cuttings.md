# Chazelle's efficient hierarchical cuttings

For n hyperplanes in general position in fixed dimension d at least 2, a nested hierarchy of cuttings ending in a (1/r)-cutting of size O(r^d), with the crossing hyperplanes listed for every cell of every level, is computable deterministically in O(n r^(d−1)) time.

**Theorem (Chazelle, 1993).** Fix $d \ge 2$. Generalized simplices, $(1/r)$-cuttings and general position are as in the Chazelle–Friedman cutting lemma. There are constants $\rho \ge 2$ and $C$ depending only on $d$ such that for every set $H$ of $n \ge 1$ hyperplanes in general position in $\mathbb{R}^d$ and every real $1 \le r \le n$, with $k = \lceil \log_\rho r \rceil$, there are families $\Xi_0 = \{\mathbb{R}^d\}, \Xi_1, \dots, \Xi_k$ such that each $\Xi_i$ is a $(1/\rho^i)$-cutting of $H$ with $|\Xi_i| \le C \rho^{id}$ and every simplex of $\Xi_i$ ($i \ge 1$) is contained in a simplex of $\Xi_{i-1}$. In particular $\Xi_k$ is a $(1/r)$-cutting with at most $C\rho^d r^d$ simplices. A deterministic real-RAM algorithm computes all the $\Xi_i$, together with the list of hyperplanes meeting the interior of every simplex of every level, in $O(n r^{d-1})$ time.

The time bound includes all conflict lists: $\sum_{i \le k} |\Xi_i| \cdot n\rho^{-i} \le C n \sum_{i \le k} \rho^{i(d-1)} = O(n \rho^{k(d-1)}) = O(n r^{d-1})$, a geometric series because $d \ge 2$. For $d = 1$ the same sum is $\Theta(n \log r)$, so the statement is restricted to $d \ge 2$ as in the source's analysis. When the conflict lists are part of the output the bound is optimal, since their total size is $\Omega(n r^{d-1})$ (source's remark).

## Expansion

Vertex-count estimation (Section 2): for a $(1/r)$-approximation $R$ of $H$ (densities of hyperplanes crossing any segment agree within $1/r$), the number of arrangement vertices inside any simplex is estimated from $R$ with error less than $n^j/r$ (Lemma 2.1, Corollary 2.2). Refinement (Section 3): to pass from $\Xi_{i-1}$ to $\Xi_i$, leave a simplex $s$ alone if it meets at most $n/\rho^i$ hyperplanes; otherwise, with $\rho_0 = \rho^i |H_s|/n \le \rho$, compute a $(1/(2d\rho_0))$-approximation $A$ of the hyperplanes $H_s$ meeting $s$ (Lemma 3.1) and a sparse $(1/(2d\rho_0))$-net $R$ of $A$ for $s$ (Lemma 3.2), and replace $s$ by the canonical triangulation of the arrangement of $R$ clipped to $s$.

Every new simplex is met by at most $n/\rho^i$ hyperplanes: a segment inside it crosses fewer than $|H_s|/(d\rho_0)$ hyperplanes, and by general position every hyperplane meeting its interior crosses one of $d$ segments near a vertex. Sparsity and the vertex-count estimate bound the number of new simplices in $s$ by $O(\rho_0^{d-1}(\log \rho_0)^d)$ plus a term proportional to the vertices of the arrangement inside $s$; summing, $|\Xi_i| \le c(\rho^i \log\rho / n)^d n^d + c \rho^{d-1}(\log\rho)^d |\Xi_{i-1}|$, which gives $|\Xi_i| \le \rho^{(i+1)d}$ for $\rho$ large. Each simplex is refined in time linear in its conflict list, which gives the stated total time.

Key unstated prerequisites needed before this node is ready for formalization:

- The cutting lemma and the definition of generalized simplices
- ε-approximations and ε-nets for hyperplanes against segments, computable in linear time for constant parameters
- Estimation of the number of arrangement vertices inside a simplex
- Canonical triangulation of an arrangement clipped to a simplex

## Depends on

- [Chazelle–Friedman cutting lemma](chazelle-friedman-cutting-lemma.md)

## Proof depends on

- [Chazelle–Friedman cutting lemma](chazelle-friedman-cutting-lemma.md)
- [ε-net theorem](../epsilon-net-theorem.md)
- [ε-sample theorem](../epsilon-sample-theorem.md)

## Sources

- B. Chazelle, "Cutting hyperplanes for divide-and-conquer", *Discrete & Computational Geometry* 9 (1993), 145–158, [https://doi.org/10.1007/bf02189314](https://doi.org/10.1007/bf02189314) (main result, stated in the abstract and proved in Section 3, with Lemma 2.1, Corollary 2.2 and Lemmas 3.1–3.2).
