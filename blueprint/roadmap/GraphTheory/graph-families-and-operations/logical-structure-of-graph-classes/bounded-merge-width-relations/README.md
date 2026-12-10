# Bounded merge-width relations

Two different kinds of ordering give small merge-width: a contraction sequence controls how many parts mix edges and nonedges, while a vertex order with small weak coloring numbers controls how many earlier neighborhoods a ball can see. The last two results start from a merge sequence instead: one turns it into a strategy in the flip-width game, and the other uses it to build a sequence for a graph whose edges have been redefined.

## Statements

- [Bounded twin-width implies bounded merge-width](twin-width-to-merge-width.md)
- [Bounded expansion implies bounded merge-width](bounded-expansion-to-merge-width.md)
- [Bounded merge-width implies bounded flip-width](merge-width-to-flip-width.md)
- [First-order interpretations preserve bounded merge-width](first-order-interpretations.md)

## Related results

Dreier and Toruńczyk prove the implication from bounded merge-width to bounded flip-width; they pose the reverse implication as a conjecture after Corollary 1.10. They compare it to the question of whether a winning strategy can always be replaced by one of a prescribed form. For nowhere dense classes they prove a different conclusion (Theorem 1.14): for each fixed finite radius $r$, the radius-$r$ merge-width of an $n$-vertex member is at most $n^{o(1)}$. This is *almost bounded* merge-width, not a constant bound.

## Sources

- Jan Dreier and Szymon Toruńczyk, [“Merge-width and First-Order Model Checking,” STOC 2025](https://doi.org/10.1145/3717823.3718259), pp. 1944–1955. The theorem numbering here follows the [full version, arXiv:2502.18065v1](https://arxiv.org/abs/2502.18065v1), Sections 1, 6 and 7.
