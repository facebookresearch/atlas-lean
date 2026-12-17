# A four-case reduction for homogeneous 3-graphs

Let $V$ be countably infinite, and let $C_1,C_2,C_3$ be symmetric irreflexive relations such that each pair of distinct vertices belongs to exactly one relation, called its color. Set $\mathcal C=\{C_1,C_2,C_3\}$. Assume homogeneity: every bijection between finite vertex subsets that preserves the color of every pair extends to a color-preserving bijection of $V$. For a symmetric irreflexive relation $E$, a disjoint union of cliques in $(V,E)$ means a partition of $V$ into nonempty parts with adjacency exactly between distinct vertices in the same part. A triangle of specified colors consists of three distinct vertices with those three pair colors, counted with multiplicity. At least one of the following holds:

- **A)** There are $a,x,c\in\mathcal C$ with $a\ne c$ and $x\ne c$, allowing $a=x$, such that for every integer $n\ge1$ there are $n$ vertices whose pairs all have color $c$, and there are triangles of colors $(a,x,c)$ and $(a,c,c)$.
- **B)** For some distinct $x,y\in\mathcal C$, the graph $(V,x\cup y)$ is a disjoint union of cliques.
- **C)** For some $x\in\mathcal C$, the graph $(V,x)$ is a disjoint union of finitely many cliques, all infinite.
- **D)** For some fixed distinct $x,y\in\mathcal C$ and every integer $n\ge1$, there are distinct vertices $v_1,\ldots,v_n$ such that, for $1\le r<s\le n$, $(v_r,v_s)\in x\cup y$ exactly when $s=r+1$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Sławomir Lasota and Radosław Piórkowski, “WQO dichotomy for 3-graphs,” Information and Computation 275 (2020), article 104541, doi:10.1016/j.ic.2020.104541; arXiv:1802.07612v3, Section 5, Lemma 1, pp. 12–14.
