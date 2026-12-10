# Nowhere density and monadic tameness in weakly sparse graph classes

Let $\mathcal C$ be a class of finite simple undirected graphs. Suppose that for some $t\ge 1$ no member contains $K_{t,t}$ as a subgraph, not necessarily induced. Under this *weak sparsity* hypothesis, the following are equivalent:

1. $\mathcal C$ is nowhere dense: for every $r\ge 0$ there is an $m\ge 1$ such that no member contains the graph obtained by subdividing every edge of $K_m$ exactly $r$ times as a subgraph.
2. $\mathcal C$ is monadically stable.
3. $\mathcal C$ is monadically dependent.

No closure of $\mathcal C$ under subgraphs or induced subgraphs is assumed.

## Proof idea

For (1) to (2), adding vertex colors does not change the underlying graph or its excluded subdivisions. Adler and Adler's theorem on superflat colored graphs therefore gives stability after every coloring. Named constants can be marked by singleton colors. For (2) to (3), a formula realizing every subset of $\{1,\ldots,k\}$ realizes the strict order pattern by choosing the subsets $\{i:i<j\}$, one for each $j$.

For (3) to (1), a semi-induced half-graph of order $2t$ would contain $K_{t,t}$ between its first $t$ row vertices and its last $t$ column vertices. Thus the [edge relation is stable](edge-stability-and-semi-induced-half-graphs.md). Monadic dependence rules out independence in particular for existential formulas with two free variables. With edge stability, this gives monadic stability by Gajarský et al., Theorem 5, (2) to (1). Now apply the weakly sparse characterization recorded by Nešetřil et al. (Figure 1, (4)): the weakly sparse monadically stable classes are precisely the nowhere dense classes, using Dvořák's induced-subdivision criterion. This last step requires no subgraph closure.

## Depends on

- [Containing a biclique as a subgraph](../../independence-and-domination/bicliques-and-the-biclique-number/contains-biclique.md)
- [Nowhere density and superflatness](monotone-graph-classes-nowhere-dense-iff-stable-iff-dependent.md)
- [Monadic stability and dependence](monadically-stable-and-monadically-dependent-classes.md)

## Proof depends on

- [Edge stability is exclusion of a semi-induced half-graph](edge-stability-and-semi-induced-half-graphs.md)
- [Transduction obstructions for monadic stability and dependence](transduction-obstructions-for-monadic-stability-and-dependence.md)

## Expansion

Give the two structural inputs their own pages: stability of superflat colored graphs (Adler–Adler, Theorem 7), and the induced-subdivision criterion (Dvořák, Theorem 5). For the converse, distinguish the criterion's bounds on average degree from the logical argument that a weakly sparse, somewhere dense class transduces all finite graphs.

## Sources

- M. Pilipczuk, [“Graph classes through the lens of logic”](https://arxiv.org/pdf/2501.04166v1), Theorem 61 and the discussion following it (both structural implications and their attribution).
- J. Gajarský et al., [“Flipper Games for Monadically Stable Graph Classes”](https://drops.dagstuhl.de/storage/00lipics/lipics-vol261-icalp2023/LIPIcs.ICALP.2023.128/LIPIcs.ICALP.2023.128.pdf), ICALP 2023, §1, p. 128:3 (the equivalence with the fixed-biclique hypothesis), Theorem 5, (2) to (1), and §2, p. 128:7 (stability implies dependence).
- J. Nešetřil, P. Ossona de Mendez, M. Pilipczuk, R. Rabinovich and S. Siebertz, “Rankwidth meets stability,” SODA 2021, [author version](https://arxiv.org/pdf/2007.07857), Figure 1, equality (4) (the weakly sparse fragment of monadic stability).
- H. Adler and I. Adler, “Interpreting nowhere dense graph classes as a classical notion of model theory,” *European Journal of Combinatorics* 36 (2014), 322–330, [accepted manuscript](https://eprints.whiterose.ac.uk/id/eprint/101104/1/adlersquare-ejc.pdf), Remark 2 and Theorem 7.
- Z. Dvořák, “Induced subdivisions and bounded expansion,” *European Journal of Combinatorics* 69 (2018), 143–148, [author version](https://arxiv.org/pdf/1706.05766v1), Theorem 5 (the induced-subdivision criterion, not a statement about unary expansions).
