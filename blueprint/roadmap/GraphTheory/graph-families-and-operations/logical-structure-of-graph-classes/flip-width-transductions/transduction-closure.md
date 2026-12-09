# Closure of bounded flip-width under transductions

If a class $\mathcal C$ of finite simple graphs has bounded flip-width and first-order transduces a class $\mathcal D$, then $\mathcal D$ has bounded flip-width. Here a transduction fixes a finite palette and a single formula; it may color the vertices, interpret a new edge relation, and take an induced subgraph. Neither class is assumed hereditary.

## Proof

Choose the palette size $c$ and formula $\varphi$ witnessing the transduction, and let $q$ be its quantifier rank. Fix $r\ge 1$. At the input radius $2^q r$ there is one width bound $K$ for all graphs of $\mathcal C$. Coloring the vertices does not change this width. The interpretation theorem therefore bounds the radius-$r$ width of every interpreted graph by $\max_{1\le j\le K}T_q(cj)$, independently of the coloring and the graph.

If $H$ is induced in an interpreted graph $J$, restrict each partition and flip in a winning strategy on $J$ to $V(H)$. The announced graph on $H$ is the corresponding induced subgraph of the announcement on $J$. Every runner path in the previous restricted flip is legal in the previous full flip, and isolation in the new full flip implies isolation in its restriction. Thus $\mathrm{fw}_r(H)\le\mathrm{fw}_r(J)$. Every member of $\mathcal D$ arises as such an $H$, so the bound holds throughout $\mathcal D$ for each $r$.

## Depends on

- [Flip-width](../flip-width.md)
- [First-order transductions of graph classes](../first-order-transduction-of-graph-classes.md)

## Proof depends on

- [Flip-width bound for first-order interpretations](interpretation-bound.md)

## Sources

- S. Toruńczyk, “Flip-width: Cops and Robber on dense graphs,” FOCS 2023. Full version, arXiv:2302.00352v3, Lemma 5.7 (induced subgraphs), Section 8.1 (transductions), Theorem 8.2 and Corollary 8.3.
