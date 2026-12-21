# Induced counting lemma for regular tuples of vertex sets

For a graph $H$ on $k$ vertices and a weighted complete graph $W$ on $\{1, \dots, k\}$ with weights $\eta_{i,j} \in [0, 1]$, put

$$
\mathrm{IC}(H, W) = \frac{1}{|\mathrm{Aut}(H)|} \sum_{\sigma} \prod_{1 \le i < j \le k} w_{i,j}(\sigma), \qquad w_{i,j}(\sigma) = \begin{cases} \eta_{i,j} & \text{if } \sigma(i)\sigma(j) \in E(H), \\ 1 - \eta_{i,j} & \text{otherwise,} \end{cases}
$$

where $\sigma$ runs over the bijections from $\{1, \dots, k\}$ to the vertex set of $H$ and $|\mathrm{Aut}(H)|$ is the number of automorphisms of $H$. If each pair $(V_i, V_j)$ were a random bipartite graph with edge probability $\eta_{i,j}$, $\mathrm{IC}(H, W) m^k$ would be the expected number of induced copies of $H$ with one vertex in each of $k$ sets of size $m$.

For every $\delta > 0$ and every integer $k \ge 1$ there is $\gamma = \gamma(\delta, k) > 0$ with the following property. Let $V_1, \dots, V_k$ be pairwise disjoint sets of $m$ vertices each in a finite simple graph $G$, such that every pair $(V_i, V_j)$ with $i < j$ is $\gamma$-regular, and let $W$ be the weighted complete graph on $\{1, \dots, k\}$ with weights $\eta_{i,j} = d(V_i, V_j)$. Then for every graph $H$ on $k$ vertices, the number of sets $\{v_1, \dots, v_k\}$ with $v_i \in V_i$ for each $i$ that induce in $G$ a graph isomorphic to $H$ lies between $(\mathrm{IC}(H, W) - \delta) m^k$ and $(\mathrm{IC}(H, W) + \delta) m^k$.

## Proof sketch

The source first counts, for each fixed bijection $\sigma$, the $k$-tuples $(v_1, \dots, v_k) \in V_1 \times \dots \times V_k$ in which $v_i v_j$ is an edge exactly when $\sigma(i)\sigma(j)$ is an edge of $H$: by the definition of a regular pair this number is within $\delta m^k/k!$ of $m^k \prod_{i<j} w_{i,j}(\sigma)$, once $\gamma$ is small enough in terms of $\delta$ and $k$ (Claim 4.4, whose proof the source omits as a standard use of regularity). Summing over the $k!$ bijections counts each induced copy $|\mathrm{Aut}(H)|$ times.

## Depends on

- [Regular pairs and regular equipartitions](regular-pairs-and-regular-equipartitions.md): $\gamma$-regular pairs and densities.

## Proof depends on

None.

## Sources

- N. Alon, E. Fischer, I. Newman and A. Shapira, "A combinatorial characterization of the testable graph properties: it's all about regularity", *SIAM Journal on Computing* 39(1):143–167, 2009, <https://doi.org/10.1137/060667177>, read in the authors' copy of the full version, <https://www.math.tau.ac.il/~asafico/charac.pdf>, which predates the journal version (its references list Fischer and Newman's SIAM paper as to appear); these locators follow that copy's numbering, and the journal version, whose numbering may differ, was not read: Section 4, Definitions 4.3 and 4.5, the discussion of random bipartite graphs before Claim 4.4 and before Claim 4.6, Claim 4.4, and Claim 4.6 with its proof. Definition 4.3 places vertex $i$ of $H$ in the set indexed by $\sigma(i)$; this page sums over the inverse bijections, which gives the same total in Definition 4.5. The source does not state that the sets are disjoint, which regular pairs require.
- E. Fischer, "The difficulty of testing for isomorphism against a graph that is given in advance", *SIAM Journal on Computing* 34(5):1147–1158, 2005, Lemma 4.2 (not read; unverified): the source points there for a proof of Claim 4.4.
