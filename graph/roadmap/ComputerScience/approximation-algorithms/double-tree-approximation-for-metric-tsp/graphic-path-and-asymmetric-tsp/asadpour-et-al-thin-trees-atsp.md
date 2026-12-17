# Asadpour–Goemans–Mądry–Oveis Gharan–Saberi thin trees for ATSP

Asadpour, Goemans, Mądry, Oveis Gharan and Saberi sample a spanning tree from a maximum-entropy distribution whose marginals match the symmetrized Held–Karp solution. The tree is $O(\log n/\log\log n)$-thin with high probability, which yields a randomized $O(\log n/\log\log n)$-approximation for ATSP.

**Theorem (Asadpour, Goemans, Mądry, Oveis Gharan and Saberi, 2017).** Let $V$ be a finite set with $n = |V| \ge 3$, let $A = \{(u, v) \in V \times V : u \ne v\}$, and let $c \colon A \to \mathbb{Q}_{\ge 0}$ satisfy $c(u, w) \le c(u, v) + c(v, w)$ for all distinct $u, v, w$ (not necessarily symmetric). Let $\mathrm{OPT}$ be the minimum cost of a Hamiltonian cycle and $\mathrm{OPT}_{\mathrm{HK}}$ the optimum of the Held–Karp relaxation: minimize $\sum_{a \in A} c(a)\,x_a$ over $x \in \mathbb{R}_{\ge 0}^{A}$ with $x(\delta^{+}(v)) = x(\delta^{-}(v)) = 1$ for every $v$ and $x(\delta^{+}(U)) \ge 1$ for every $\emptyset \ne U \subsetneq V$. There are an absolute constant $C$ and a randomized algorithm, running in time polynomial in $n$ and the binary encoding length of $c$, that outputs a Hamiltonian cycle of cost at most

$$
C\,\frac{\log n}{\log \log n}\,\mathrm{OPT}_{\mathrm{HK}} \le C\,\frac{\log n}{\log \log n}\,\mathrm{OPT}
$$

with probability $1 - o(1)$ as $n \to \infty$. The key step: let $x^{\ast}$ be an optimal (vertex) Held–Karp solution, $z^{\ast}_{\{u,v\}} = (1 - \tfrac{1}{n})(x^{\ast}_{uv} + x^{\ast}_{vu})$ for unordered pairs, and $E = \{\{u, v\} : z^{\ast}_{\{u,v\}} > 0\}$ its support. Then $z^{\ast}$ lies in the relative interior of the spanning tree polytope of the graph $(V, E)$, and one can compute in polynomial time weights $\lambda \in \mathbb{R}_{>0}^{E}$ such that the $\lambda$-uniform distribution on spanning trees of $(V, E)$ (probability proportional to $\prod_{e \in T} \lambda_e$) has marginals $\Pr[e \in T] \le (1 + \varepsilon) z^{\ast}_e$ for all $e \in E$, for any fixed $\varepsilon > 0$; a tree $T$ sampled from it is $\beta$-thin, i.e. $|T \cap \delta(U)| \le \beta\, z^{\ast}(\delta(U))$ for all $\emptyset \ne U \subsetneq V$, with $\beta = O(\log n/\log\log n)$, with high probability.

## Expansion

Since edges outside the support have marginal zero, the distribution must live on spanning trees of the support graph $(V, E)$; on that graph $z^{\ast}$ is a point of the relative interior of the spanning tree polytope (this is where the factor $1 - \frac1n$ is used), and the source computes $\lambda$ whose $\lambda$-uniform distribution approximates the prescribed marginals from above within a factor $1 + \varepsilon$. This is an approximation of the maximum-entropy distribution with marginals $z^{\ast}$, not that distribution itself. $\lambda$-uniform distributions are negatively correlated on edge sets, so for each cut the number of tree edges crossing it obeys Chernoff-type upper-tail bounds; combined with Karger's bound on the number of cuts of $z^{\ast}$-value at most $k$ times the minimum (the minimum cut of $z^{\ast}$ is at least $2(1 - \frac1n)$) and a union bound, a single sampled tree fails to be $\beta$-thin with probability at most $1/n$ (the constant in $\beta$ is chosen for this). Its expected cost $\mu$ for the symmetrized costs $\min(c(u,v), c(v,u))$ is at most $(1+\varepsilon)$ times the cost of $z^{\ast}$, which is at most $\mathrm{OPT}_{\mathrm{HK}}$. The algorithm samples $k = \lceil 2\log_2 n \rceil$ trees independently and keeps the cheapest one; it never tests thinness, which would require checking all cuts. By the union bound all $k$ sampled trees are $\beta$-thin simultaneously with probability at least $1 - k/n$, so the kept tree is $\beta$-thin on that event. By Markov's inequality each tree costs more than $2\mu$ with probability at most $1/2$, independently, so the cheapest one costs more than $2\mu$ with probability at most $2^{-k} \le n^{-2}$. Hence with probability at least $1 - k/n - n^{-2} = 1 - o(1)$ the kept tree is $\beta$-thin and costs at most $2(1+\varepsilon)\,\mathrm{OPT}_{\mathrm{HK}}$. Finally, orient $T$ and augment it to an Eulerian connected multigraph by a minimum-cost circulation with lower bounds from the orientation; thinness and Hoffman's circulation theorem bound its cost by $O(\beta)\,\mathrm{OPT}_{\mathrm{HK}}$, and shortcutting an Euler tour gives the Hamiltonian cycle.

Key unstated prerequisites needed before this node is ready for formalization:

- Polynomial-time solution of the Held–Karp relaxation (by the ellipsoid method with a minimum-cut separation oracle) on rational data, and the encoding length of an optimal vertex.
- Spanning tree polytope of the support graph and the membership of $(1-\tfrac1n)$ times the symmetrized Held–Karp solution in its relative interior.
- $\lambda$-uniform distributions over spanning trees with prescribed upper marginals, their polynomial-time computation and sampling.
- Negative correlation of edge indicators under $\lambda$-uniform distributions, giving Chernoff upper-tail bounds for cut counts.
- Karger's bound on the number of approximately minimum cuts.
- Hoffman's circulation theorem and the lemma that an $\alpha$-thin spanning tree of cost $O(\mathrm{OPT}_{\mathrm{HK}})$ yields a tour of cost $O(\alpha)\,\mathrm{OPT}_{\mathrm{HK}}$.

## Depends on

- [Maximum-entropy and lambda-uniform distributions over spanning trees](../../metric-k-center-steiner-tree-and-tsp/max-entropy-metric-tsp/max-entropy-spanning-tree-distribution.md)

## Proof depends on

- [Maximum-entropy and lambda-uniform distributions over spanning trees](../../metric-k-center-steiner-tree-and-tsp/max-entropy-metric-tsp/max-entropy-spanning-tree-distribution.md)
- [Spanning tree polytope of a connected graph](../../metric-k-center-steiner-tree-and-tsp/max-entropy-metric-tsp/spanning-tree-polytope.md)
- [Negative dependence and Poisson-binomial counts under strongly Rayleigh measures](../../metric-k-center-steiner-tree-and-tsp/max-entropy-metric-tsp/strongly-rayleigh-negative-dependence.md)

## Sources

- A. Asadpour, M. X. Goemans, A. Mądry, S. Oveis Gharan and A. Saberi, "An $O(\log n/\log\log n)$-approximation algorithm for the asymmetric traveling salesman problem", Operations Research 65(4) (2017), 1043–1061, [https://doi.org/10.1287/opre.2017.1603](https://doi.org/10.1287/opre.2017.1603) (main theorem in Section 1; the maximum-entropy sampling on the support graph, thinness and the thin-tree-to-tour reduction in the subsequent sections).
