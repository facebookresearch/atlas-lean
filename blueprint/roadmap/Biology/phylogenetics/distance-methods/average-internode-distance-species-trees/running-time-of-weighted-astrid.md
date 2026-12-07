# Running time of weighted ASTRID

This page asks how long weighted ASTRID takes on $k$ gene trees and $n$ species. The method has two steps: it computes the weighted average intertaxon distance matrix, and then it runs a balanced minimum evolution local search on that matrix.

**Setting.** Let $\mathcal G$ be a collection of $k$ unrooted gene trees, each on a subset of $n$ species. For a gene tree $G$ and taxa $u,v$ of $G$, let $P_G(u,v)$ be the set of edges on the path between their leaves. Let $\mathcal G_{u,v}$ be the gene trees containing both $u$ and $v$.

Each edge $e$ of a gene tree gets a weight $w(e)\ge 0$, and the weighted distance is $d_G(u,v)=\sum_{e\in P_G(u,v)}w(e)$. Two weights are used:

- branch support $w(e)=s(e)\in[0,1]$, the confidence that $e$ is correctly estimated, with $s(e)=1$ for edges incident to a leaf (wASTRID-s);
- branch length $w(e)=l(e)$, the length of $e$ (wASTRID-pl).

The *weighted average intertaxon distance matrix* is

$$\bar d(u,v)=\frac{1}{|\mathcal G_{u,v}|}\sum_{G\in\mathcal G_{u,v}}d_G(u,v).$$

The balanced minimum evolution (BME) local search on $\bar d$ starts from a greedy tree and applies NNI (nearest-neighbor interchange) or SPR (subtree prune and regraft) moves. Let $p$ be the number of such moves it performs.

**Theorem (running time).** The weighted average intertaxon distance matrix can be computed in $O(kn^2)$ time, and BME local search with $p$ NNI or SPR moves on it takes $O(pn^2)$ time, so the total time is $O((k+p)n^2)$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Assigning the weights to edges and computing all pairwise path sums by a traversal from each leaf costs $O(n^2)$ per gene tree.

## Sources

- Liu B, Warnow T, "Weighted ASTRID: fast and accurate species trees from weighted internode distances", Algorithms Mol Biol 2023 Jul 19;18:6, Theorem 2, <https://doi.org/10.1186/s13015-023-00230-6>, PMCID PMC10355063.
