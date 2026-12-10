# Classes of bounded expansion, clique-width or twin-width have bounded flip-width

Let $\mathcal C$ be a class of finite simple graphs. If $\mathcal C$ has [bounded expansion](flip-width-containments/shallow-topological-density.md), bounded clique-width, or [bounded twin-width](flip-width-containments/twin-width.md), then it has bounded flip-width. That is, for each finite radius $r$ there is a number $k_r$ such that $\mathrm{fw}_r(G)\le k_r$ for every $G\in\mathcal C$.

The [clique-width equivalence (item 4)](flip-width-containments/infinite-radius-and-clique-width.md) states that a class has bounded clique-width if and only if its radius-$\infty$ flip-width is bounded.

## Proof

In the bounded-expansion and bounded-twin-width cases, the respective containment theorems supply $k_r$ directly. In the bounded-clique-width case the infinite-radius characterization gives a single width bound even when the runner may move an arbitrary distance. A winning flipper strategy at that width still wins when the runner's moves are restricted to paths of length at most $r$.

## Depends on

- [Bounded expansion via shallow topological minors](flip-width-containments/shallow-topological-density.md)
- [Clique-width at most $k$](../../planar-graphs-and-minors/rank-width-and-vertex-minors/has-clique-width-at-most.md)
- [Twin-width via red graphs](flip-width-containments/twin-width.md)
- [Flip-width](flip-width.md)

## Proof depends on

- [Bounded expansion implies bounded flip-width](flip-width-containments/bounded-expansion-implies-bounded-flip-width.md)
- [Infinite-radius flip-width and clique-width](flip-width-containments/infinite-radius-and-clique-width.md)
- [Bounded twin-width implies bounded flip-width](flip-width-containments/bounded-twin-width-implies-bounded-flip-width.md)

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023, 663–700, doi:10.1109/FOCS57990.2023.00045; full version arXiv:2302.00352v3, Theorems 2.5(3), 2.6 and 2.7, and the opening of §7 for the clique-width consequence.
