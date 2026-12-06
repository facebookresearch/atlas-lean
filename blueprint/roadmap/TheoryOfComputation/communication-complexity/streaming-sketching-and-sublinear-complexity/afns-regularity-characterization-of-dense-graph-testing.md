# Alon–Fischer–Newman–Shapira characterization of testable dense graph properties

A dense graph property $\mathcal{P}$ admits a two-sided constant-query tester depending only on $\varepsilon$ if and only if $\mathcal{P}$ is regular-reducible, linking dense property testing directly to Szemerédi's regularity lemma.

## Statement

In the dense graph model with normalized edit distance $\mathrm{dist}(G, G') / \binom{n}{2}$, a graph property $\mathcal{P}$ is *two-sided testable with constant query complexity* if for every $\varepsilon \in (0, 1)$ there exists $q(\varepsilon) \in \mathbb{N}$ (independent of $n$) and a randomized adjacency-query algorithm making at most $q(\varepsilon)$ queries that accepts every $G \in \mathcal{P}$ with probability at least $2/3$ and rejects every $G$ at normalized distance greater than $\varepsilon$ from $\mathcal{P}$ with probability at least $2/3$.

A *Szemerédi regularity instance* $R = (\gamma, k, (\eta_{i, j}), \bar{R})$ of complexity $\max(k, 1/\gamma) \le r$ specifies a regularity parameter $\gamma > 0$, a part count $k$, target edge densities $\eta_{i, j} \in [0, 1]$ for $1 \le i < j \le k$, and a fixed set $\bar{R}$ of at most $\gamma \binom{k}{2}$ exceptional pairs; a graph $G$ *satisfies* $R$ if $V(G)$ admits an equipartition into $k$ parts $V_1, \dots, V_k$ in which every pair $(V_i, V_j) \notin \bar{R}$ is $\gamma$-regular with edge density $\eta_{i, j}$. Call $\mathcal{P}$ *regular-reducible* if for every $\delta > 0$ there exists $r = r(\delta) \in \mathbb{N}$ such that for every integer $n \ge 1$ there exists a family $\mathcal{R}_n$ of at most $r$ regularity instances of complexity at most $r$ such that:

1. every $n$-vertex graph $G \in \mathcal{P}$ is $\delta$-close to satisfying some regularity instance $R \in \mathcal{R}_n$;
2. for every $\varepsilon > \delta$, every $n$-vertex graph $G$ that is $\varepsilon$-far from $\mathcal{P}$ is $(\varepsilon - \delta)$-far from satisfying every $R \in \mathcal{R}_n$.

Then $\mathcal{P}$ is two-sided testable with constant query complexity if and only if $\mathcal{P}$ is regular-reducible.

## Expansion

Break the Alon–Fischer–Newman–Shapira characterization into five modular lemmas:

1. *Regularity instance and equipartition approximation*: define regularity instances $(\gamma, k, (\eta_{i, j}), \bar{R})$ and regular-reducibility of a graph property $\mathcal{P}$.
2. *Strong Szemerédi regularity lemma*: strengthen Szemerédi's regularity lemma to produce a pair of nested equipartitions whose index difference is arbitrarily small.
3. *Testing regularity instances*: show that for every fixed regularity instance, sampling a constant-size random induced subgraph decides within edit distance $\varepsilon$ whether a graph admits a matching regular equipartition.
4. *Sufficiency*: combine testing of each regularity instance in $\mathcal{R}_n$ to build a canonical tester for any regular-reducible property.
5. *Necessity*: given any canonical constant-query tester for $\mathcal{P}$, apply the strong regularity lemma and counting lemma to show that its acceptance probability depends only on the graph's reduced regular weighted graph, proving regular-reducibility.

## Depends on

- [Property testing in the dense graph model](../../../ComputerScience/randomized-algorithms/property-testing-of-graphs-and-functions/dense-graph-property-testing-model.md)

## Proof depends on

- [Property testing in the dense graph model](../../../ComputerScience/randomized-algorithms/property-testing-of-graphs-and-functions/dense-graph-property-testing-model.md)
- [Goldreich–Trevisan: canonical testers suffice in the dense graph model](../../../ComputerScience/randomized-algorithms/property-testing-of-graphs-and-functions/canonical-testers-in-dense-graph-model.md)

## Background

- [Triangle-freeness is testable with a constant number of queries](../../../ComputerScience/randomized-algorithms/property-testing-of-graphs-and-functions/triangle-freeness-is-testable.md): Triangle-freeness is a prototypical hereditary property testable with constant queries.
- [Weak regularity lemma (Frieze–Kannan)](../../../GraphTheory/random-graphs/graph-limits/exists-cut-norm-sub-partition-average-le.md): Weak Frieze–Kannan regularity lemma in the cut-norm setting.

## Sources

- N. Alon, E. Fischer, I. Newman, and A. Shapira, "A combinatorial characterization of the testable graph properties: it's all about regularity", *SIAM Journal on Computing* 39(1):143–167, 2009, Theorem 1.2, [https://doi.org/10.1137/060667177](https://doi.org/10.1137/060667177).
- O. Goldreich, *Introduction to Property Testing*, Cambridge University Press, 2017, Chapter 8, Section 8.5, [https://doi.org/10.1017/9781108135252](https://doi.org/10.1017/9781108135252).
