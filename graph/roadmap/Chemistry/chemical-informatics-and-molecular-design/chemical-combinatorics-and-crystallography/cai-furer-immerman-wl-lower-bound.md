# Cai-Furer-Immerman Weisfeiler-Leman Lower Bound

For every $k$ there are pairs of non-isomorphic bounded-degree graphs with $O(k)$ vertices that the $k$-dimensional Weisfeiler-Leman algorithm cannot tell apart, so no fixed-dimension refinement is a complete isomorphism test.

For $k\geq1$, let $k$-WL denote the $k$-dimensional Weisfeiler-Leman algorithm in the convention of Cai, Furer and Immerman, under which $k$-WL distinguishes two graphs if and only if some sentence of $C^{k+1}$ does, where $C^{m}$ is first-order logic with counting quantifiers $\exists^{\geq j}$ ($j\geq1$) using at most $m$ distinct variables, possibly reused. Graphs may carry vertex colors, which are part of the structure.

**Theorem.** There are absolute constants $c,D>0$ such that for every integer $k\geq1$ there exist finite vertex-colored graphs $G_k$ and $H_k$ with the following properties:

1. $G_k$ and $H_k$ have the same number $n_k\leq ck$ of vertices, and every vertex in either graph has degree at most $D$;
2. $G_k$ and $H_k$ are not isomorphic;
3. $G_k$ and $H_k$ satisfy exactly the same $C^{k+1}$ sentences, equivalently $k$-WL does not distinguish them.

Consequently identifying all graphs on $n$ vertices in counting logic requires $\Omega(n)$ variables.

## Context

The theorem shows that refinement procedures of Morgan or Weisfeiler-Leman type, however many vertices they track jointly, cannot provide complete canonical labeling for all molecular or general graphs; its graphs are the standard benchmarks for graph isomorphism heuristics and graph neural network expressivity.

## Depends on

None.

## Proof depends on

None.

## Expansion

Start from a 3-regular connected base graph $B$ with treewidth, or more precisely separator size, linear in its number of vertices, which exists by expander constructions. Replace each base vertex by the Furer gadget, whose automorphisms realize exactly the even subsets of flips of its incident edges, and connect gadgets along base edges; twisting one base edge yields $H_k$ from $G_k$, and a parity argument shows $G_k\not\cong H_k$. Equivalence in $C^{k+1}$ is shown with the bijective $(k+1)$-pebble game: Duplicator hides the twist on an edge outside the pebbled region and moves it along paths avoiding pebbles, which is possible because small vertex sets do not separate the expander. Prerequisites are the bijective pebble game characterization of $C^{m}$ and of $k$-WL, existence of bounded-degree expanders with linear separators, and the gadget parity lemma.

## Sources

- [J.-Y. Cai, M. Furer, N. Immerman, An optimal lower bound on the number of variables for graph identification, Combinatorica 12 (1992) 389-410](https://doi.org/10.1007/BF01305232)
