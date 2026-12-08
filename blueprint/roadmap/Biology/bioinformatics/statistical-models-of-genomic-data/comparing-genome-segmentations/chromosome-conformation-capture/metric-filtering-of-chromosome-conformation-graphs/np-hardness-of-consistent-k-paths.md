# NP-hardness of Consistent-k-Paths

This page asks how hard it is to filter a chromosome conformation graph. The kept edges must be metrically consistent with the short paths between their endpoints, and their total confidence must be as large as possible.

**Problem (Consistent-$k$-Paths).** Given an integer $k \ge 2$ and a graph $G = (V,E)$ whose edges carry a nonnegative length $d(e)$ (an inferred spatial distance) and a positive reward $r(e)$ (a confidence), find $S \subseteq E$ maximizing $R(S) = \sum_{e\in S} r(e)$ such that every $e \in S$ is $k$-consistent: for every path $P$ of at most $k$ edges of $S$ joining the endpoints of $e$,

$$\sum_{e'\in P} d(e') \ \ge\ d(e). \tag{1}$$

Here $V$ is the vertex set of $G$, $E$ is its edge set, $S$ is the set of kept edges and $R(S)$ is their total reward.

**Theorem.** Consistent-$k$-Paths is NP-hard for every $k \ge 2$.

## Depends on

None.

## Proof depends on

- [INDEPENDENT-SET is NP-hard](../../../../../../TheoryOfComputation/np-completeness/graph-covering-and-domination/clique-independent-set-and-vertex-cover/part-08/ind-set-dec-np-hard.md)

## Expansion

The reduction is from Independent Set. Given $G$ and $\ell$, add a vertex $u$ joined to every vertex, give the original edges $d = r = 3$ and the new edges $d = r = 1$. Any path of three or more edges has length at least $3$ and so violates nothing; violations come only from triangles $u,v,w$ with $\{v,w\} \in E$, since $1 + 1 < 3$. Taking all original edges plus the spokes to an independent set $I$ is consistent with reward $3|E| + |I|$. Conversely, an optimal solution can be assumed to contain all original edges (swapping a spoke for a missing original edge never lowers the reward), and then the chosen spokes must end in an independent set; so reward $\ge 3|E| + \ell$ is achievable iff $G$ has an independent set of size $\ell$.

## Sources

- G. Duggal, R. Patro, E. Sefer, H. Wang, D. Filippova, S. Khuller, C. Kingsford, "Resolving spatial inconsistencies in chromosome conformation measurements", Algorithms for Molecular Biology 8:8 (2013), Theorem 1, <https://doi.org/10.1186/1748-7188-8-8>, PMCID PMC3655033.
