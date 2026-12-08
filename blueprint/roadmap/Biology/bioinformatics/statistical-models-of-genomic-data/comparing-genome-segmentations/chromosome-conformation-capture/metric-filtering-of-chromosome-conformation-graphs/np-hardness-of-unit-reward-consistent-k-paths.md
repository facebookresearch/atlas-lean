# NP-hardness of unit-reward Consistent-k-Paths

This page asks whether metric filtering of a chromosome conformation graph stays hard when every edge has the same confidence. The kept edges must be metrically consistent with the short paths between their endpoints, and as many of them as possible must be kept.

**Problem (Consistent-$k$-Paths).** Given an integer $k \ge 2$ and a graph $G = (V,E)$ whose edges carry a nonnegative length $d(e)$ (an inferred spatial distance) and a positive reward $r(e)$ (a confidence), find $S \subseteq E$ maximizing $R(S) = \sum_{e\in S} r(e)$ such that every $e \in S$ is $k$-consistent: for every path $P$ of at most $k$ edges of $S$ joining the endpoints of $e$,

$$\sum_{e'\in P} d(e') \ \ge\ d(e). \tag{1}$$

Here $V$ is the vertex set of $G$, $E$ is its edge set, $S$ is the set of kept edges and $R(S)$ is their total reward. "All rewards are $1$" means that $r(e) = 1$ for every edge $e \in E$.

**Theorem.** For every $k \ge 2$, Consistent-$k$-Paths remains NP-hard when all rewards are $1$.

## Depends on

None.

## Proof depends on

- [INDEPENDENT-SET is NP-hard](../../../../../../TheoryOfComputation/np-completeness/graph-covering-and-domination/clique-independent-set-and-vertex-cover/part-08/ind-set-dec-np-hard.md)
- [NP-hardness of Consistent-k-Paths](np-hardness-of-consistent-k-paths.md)

## Expansion

With unit rewards the same swap argument works with threshold $|E| + \ell$.

## Sources

- G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller, C. Kingsford, "Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for Molecular Biology 8:8 (2013), Corollary 1, <https://doi.org/10.1186/1748-7188-8-8>, PMCID PMC3655033.
