# A random sample keeps the regular equipartitions of a graph

Let $\delta > 0$ and $0 < \gamma \le 1$. An equipartition $\mathcal U = \{U_1, \dots, U_k\}$ of one graph is *$\delta$-similar* to a $\gamma$-regular equipartition $\mathcal V = \{V_1, \dots, V_k\}$ of the same order of a possibly different graph if

1. $|d(U_i, U_j) - d(V_i, V_j)| \le \delta$ for all $1 \le i < j \le k$;
2. $(U_i, U_j)$ is $(\gamma + \delta)$-regular whenever $(V_i, V_j)$ is $\gamma$-regular.

For every integer $k \ge 1$ and every $\delta > 0$ there is an integer $q = q(k, \delta)$ with the following property for every $\gamma$ with $\delta \le \gamma \le 1$ and every $k' \le k$. Let $G$ be a graph with at least $q$ vertices and let $Q$ be a set of $q$ of its vertices chosen uniformly at random. With probability at least $2/3$, both of the following hold, for all equipartitions at once:

1. for every $\gamma$-regular equipartition $\mathcal V$ of $G$ of order $k'$, the induced subgraph $G[Q]$ has an equipartition of order $k'$ that is $\delta$-similar to $\mathcal V$;
2. for every $\gamma$-regular equipartition $\mathcal U$ of $G[Q]$ of order at most $k'$, the graph $G$ has an equipartition of the same order that is $\delta$-similar to $\mathcal U$.

## Expansion

Break the proof of Lemma 5.2 of the source into pages:

1. A weaker sampling lemma, which the source quotes from Fischer (Lemma 5.3): if $G$ has a $\gamma$-regular equipartition of order $k' \le k$ for $\delta \le \gamma \le 1$, then with probability at least $2/3$ a sample of $q_{5.3}(k, \delta)$ vertices has an equipartition of the same order whose densities are within $\delta$ of those of $G$ and whose pairs are $50 \gamma^{1/5}$-regular where those of $G$ are $\gamma$-regular.
2. The transfer lemma (Lemma 5.5, with Definition 5.4 and Claims 5.6 to 5.8): for every $k$ and $\delta$ there is $\zeta > 0$ such that, if two graphs have $(\zeta, \zeta)$-similar equipartitions of the same order $\ell \ge 1/\zeta$ (densities within $\zeta$, and all but $\zeta \binom{\ell}{2}$ pairs $\zeta$-regular in both), then every $\gamma$-regular equipartition of the first graph of order $k' \le k$ has a $\delta$-similar equipartition of the second graph.
3. The combination: apply the regularity lemma to $G$ with a small parameter $\zeta$, the weaker sampling lemma to transfer that one partition to the sample, and the transfer lemma in both directions.

## Depends on

- [Regular pairs and regular equipartitions](regular-pairs-and-regular-equipartitions.md): densities, regular pairs and equipartitions.

## Proof depends on

- [Szemerédi's regularity lemma for equipartitions](szemeredi-regularity-lemma-for-equipartitions.md): the fine regular equipartition of $G$ in step 3.

## Sources

- N. Alon, E. Fischer, I. Newman and A. Shapira, "A combinatorial characterization of the testable graph properties: it's all about regularity", *SIAM Journal on Computing* 39(1):143–167, 2009, <https://doi.org/10.1137/060667177>, read in the authors' copy of the full version, <https://www.math.tau.ac.il/~asafico/charac.pdf>, which predates the journal version (its references list Fischer and Newman's SIAM paper as to appear); these locators follow that copy's numbering, and the journal version, whose numbering may differ, was not read: Section 5, Definition 5.1 ($\delta$-similar), Lemma 5.2 (the statement) and the remark after it (all regular equipartitions are covered, not a fixed one), Lemma 5.3, Definition 5.4, Lemma 5.5 with Claims 5.6 to 5.8, and the proof of Lemma 5.2. The source speaks of a sample of $q$ vertices, which this page reads as a uniformly random set of $q$ vertices, and it does not state the bound $|V(G)| \ge q$.
- E. Fischer, "Testing graphs for colorability properties", *Random Structures & Algorithms* 26(3):289–309, 2005, <https://doi.org/10.1002/rsa.20037> (not read; unverified): credited for the weaker sampling lemma of item 1 of the Expansion, as the source above credits it.
