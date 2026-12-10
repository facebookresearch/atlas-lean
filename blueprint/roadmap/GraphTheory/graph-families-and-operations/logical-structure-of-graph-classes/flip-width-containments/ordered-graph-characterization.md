# The converse for ordered graphs

For a class of finite **ordered graphs** $(V,E,<)$, bounded twin-width is equivalent to bounded flip-width. The latter means a separate uniform bound for each finite radius. Both widths are taken on the structure with its edge relation **and its specified total order**, not on the graph obtained by forgetting the order.

For twin-width, two parts must be homogeneous for both relations in both directions to avoid a red edge. In the binary-structure flipper game a single partition into at most $k$ parts serves both relations. For each relation, its truth value can be toggled on selected ordered pairs of parts. Movement uses the undirected Gaifman graph of the previous flip: distinct vertices are neighbors when a flipped relation contains the pair in either direction. Forgetting the order before the game changes this adjacency.

## Depends on

- [Twin-width via red graphs](twin-width.md)
- [Flip-width](../flip-width.md)

## Expansion

Extend the uncontraction strategy to binary structures for the forward implication. For the converse, compare the binary-structure game with the cut-flip game on intervals (Lemma 7.2); then use the rich-division obstruction to show that bounded radius-one ordered cut-flip width bounds twin-width (Lemma 7.5). That radius-one parameter belongs to the cut-flip game, not the ordinary graph game.

## Sources

- S. Toruńczyk, *Flip-width: Cops and Robber on dense graphs*, FOCS 2023; full version arXiv:2302.00352v3, Theorem 2.8 and §7, Theorem 7.3 (conditions 1 and 2); §7 and Appendix B.4 for the binary-structure game.
