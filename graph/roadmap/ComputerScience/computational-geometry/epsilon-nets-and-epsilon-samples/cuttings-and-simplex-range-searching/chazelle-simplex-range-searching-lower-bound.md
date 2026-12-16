# Chazelle's lower bound for simplex range searching

In the semigroup arithmetic model, simplex range searching on random point sets with storage m ≥ n needs query time about n over the square root of m in the plane and (n/log n)/m^(1/d) in dimension d ≥ 3, even for slab queries.

**Theorem (Chazelle, 1989).** Let $(\mathcal{G}, +)$ be a *faithful* commutative semigroup: for every $n$, distinct $T_1, T_2 \subseteq \{1, \dots, n\}$ and positive integers $\alpha_i, \beta_j$ there are values $s_1, \dots, s_n$ with $\sum_{i \in T_1}\alpha_i s_i \ne \sum_{j \in T_2}\beta_j s_j$. In the *arithmetic model*, a storage scheme of size $m$ for a point set $P = \{p_1, \dots, p_n\}$ is a list of $m$ linear forms $\sum_i a_i s_i$ with nonnegative integer coefficients, not all zero; for every query $q$ with $P \cap q \ne \emptyset$ it must express $\sum_{p_i \in q} w(p_i)$ as a positive integer combination of stored forms for every weight assignment $w$, and the cost of $q$ is the least number of stored forms needed. Let $t(n, m)$ be the maximum over $n$-point sets $P \subset [0,1]^d$ of the minimum over schemes of size $m$ of the maximum query cost over simplices. For every fixed $d \ge 2$ there are $c > 0$ and $n_0$ such that for all $n \ge n_0$ and $m \ge n$,

$$
t(n, m) \ge c \frac{n}{\sqrt{m}} \ (d = 2), \qquad t(n, m) \ge c \frac{n / \log n}{m^{1/d}} \ (d \ge 3).
$$

Stronger forms (Lemma 4.20): for any fixed $0 < \varepsilon < 1$, a set of $n$ independent uniform points in $[0,1]^d$ satisfies, with probability greater than $1 - \varepsilon$ for $n$ large, $m t^2 > c n^2$ ($d = 2$) or $m t^d > c(n/\log n)^d$ ($d > 2$) for every scheme of size $m$, where $t$ is the maximum cost over slabs of a fixed suitable width; the bounds therefore hold on average as well as in the worst case, and also for queries restricted to such slabs (a slab clipped to the cube is a union of at most $d!$ simplices).

## Expansion

Graph model (Section 2): a storage scheme corresponds to a cover of the bipartite characteristic graph between points and queries, with each generator a cluster of points, and each query's point set must be a union of at most $t$ clusters (Lemma 2.1, using faithfulness). A counting argument (the Core Lemma) shows that if the characteristic graph has many edges but no large complete bipartite subgraphs, then $m$ and $t$ cannot both be small.

Integral geometry and random points (Sections 4.2–4.4): for slabs of fixed width, two points lie together in a set of slabs of measure proportional to their distance, and a random point set is well scattered, so clusters with at least two points inside a slab are spread out; integrating over the slab space (Lemmas 4.17–4.19) yields $m t^2 > c n^2$ in the plane and the analogous inequality in higher dimensions, with a logarithmic loss from the scattering estimate.

Key unstated prerequisites needed before this node is ready for formalization:

- The arithmetic (semigroup) model of range searching and faithful semigroups
- Bipartite covers and the absence of large complete bipartite subgraphs
- Integral geometry of slabs and scattering properties of random point sets

## Depends on

None.

## Proof depends on

None.

## Sources

- B. Chazelle, "Lower bounds on the complexity of polytope range searching", *Journal of the American Mathematical Society* 2(4) (1989), 637–666, [https://doi.org/10.1090/s0894-0347-1989-1001852-0](https://doi.org/10.1090/s0894-0347-1989-1001852-0) (Lemma 4.20 and Theorem 4.21; model definitions in Section 2).
