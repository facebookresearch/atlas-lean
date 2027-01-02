# NP-hardness of consistent path filtering

**Problem (Consistent-$k$-Paths).** Given an integer $k \ge 2$ and a graph $G = (V,E)$ whose edges carry a nonnegative length $d(e)$ (an inferred spatial distance) and a positive reward $r(e)$ (a confidence), find $S \subseteq E$ [maximizing](../../../../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/walks-and-paths/is-max-reward-consistent.md) $\sum_{e\in S} r(e)$ such that $S$ is [$k$-consistent](../../../../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/walks-and-paths/is-consistent-edge-set.md): for every $e \in S$ and every path $P$ of at most $k$ edges of $S$ joining the endpoints of $e$,

$$\sum_{e'\in P} d(e') \ \ge\ d(e).$$

The case $k = 2$, where only triangles must satisfy the triangle inequality, is [ConsT](../../is-cons-t.md). The case $k = |V| - 1$, where every path counts, is [ConsP](../../is-cons-p.md).

The hardness statement is about the threshold version, with natural numbers as data and with $k$ allowed to depend on the number of vertices. Let $\kappa : \mathbb{N} \to \mathbb{N}$ satisfy $\kappa(n) \ge 2$ for every $n \ge 3$. The [decision problem Consistent-$\kappa$-Paths](../../consistent-paths-dec.md) asks, given a graph on $n$ vertices whose edges have lengths in $\mathbb{N}$ and rewards in $\mathbb{N}_{>0}$, and a threshold $\theta \in \mathbb{N}$, whether some $\kappa(n)$-consistent set $S$ of edges has $\sum_{e \in S} r(e) \ge \theta$. Instances are read from bit strings through a fixed encoding; a bit string that decodes to no instance, or to a malformed one, is a no-instance.

**Theorem** (Duggal et al., Theorem 1). For every such $\kappa$, Consistent-$\kappa$-Paths is [NP-hard](../../../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/nphard.md): every decision problem in NP has a polynomial-time many-one reduction to it.

The constant functions $\kappa = k$ with $k \ge 2$ and the function $\kappa(n) = n - 1$ satisfy the condition, so the theorem covers Consistent-$k$-Paths for every $k \ge 2$, and ConsP. It does not say that the problem is in NP.

## Informally uses

- [INDEPENDENT-SET is NP-hard](../../../../../../TheoryOfComputation/np-completeness/graph-covering-and-domination/cliques-independent-sets-and-bicliques/clique-independent-set-and-vertex-cover/part-08/ind-set-dec-np-hard.md)
- [Consistent filterings of the apex join](../../../../../../GraphTheory/paths-cycles-connectivity/walks-and-distances/walks-and-paths/exists-is-consistent-edge-set-apex-join.md)

## Sources

- G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller, C. Kingsford, "Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for Molecular Biology 8:8 (2013), Problem 1 (Eq 1), Definitions 1–2 and Theorem 1, <https://doi.org/10.1186/1748-7188-8-8>, PMCID PMC3655033.
