# The Kosaraju–Lambert–Mayr–Sacerdote–Tenney decomposition

For every [vector addition system](labelled-vector-addition-systems.md) $\mathcal{V}$ and configurations $s$ and $s'$, there is a finite set $F$ of perfect [marked reachability graph sequences](marked-reachability-graph-sequences.md) for $(s, \mathcal{V}, s')$, computable from $(s, \mathcal{V}, s')$, such that

$$L(s, \mathcal{V}, s') = \bigcup_{U \in F} L(U).$$

## Depends on

- [Vector addition systems with labelled actions](labelled-vector-addition-systems.md)
- [Marked reachability graph sequences](marked-reachability-graph-sequences.md)

## Expansion

This page needs a decomposition before its proof prerequisites can be listed. The source attributes the theorem to Kosaraju and Lambert and outlines its proof in Section 3.3; a good expansion follows Lambert's proof, each step on its own page:

- a well-founded order on marked reachability graph sequences;
- a starting sequence whose language is $L(s, \mathcal{V}, s')$ (Example 3.1 of the source);
- for a sequence that fails the large solution condition, or one of whose marked reachability graphs fails the input or output loop condition, a computable finite set of smaller sequences whose languages have the same union, which uses the [characterization of perfect sequences](characterization-of-perfect-sequences.md).

## Sources

- J. Leroux, "The general vector addition system reachability problem by Presburger inductive invariants", *Logical Methods in Computer Science* 6(3:22), 2010, <https://arxiv.org/abs/1009.1076>, Section 3.3 and Theorem 3.7 ("Fundamental Decomposition", attributed to Kosaraju (1982) and Lambert (1992)), pp. 8–9, and Example 3.1, p. 5.
