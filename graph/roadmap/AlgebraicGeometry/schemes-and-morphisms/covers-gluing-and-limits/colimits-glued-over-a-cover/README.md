# Colimits glued over a cover

Fix a scheme $S$, an index category $J$, and a property $P$ of scheme morphisms containing identities and stable under composition and base change. Assume $P$ is Zariski-local on the target: it can be tested after restricting a morphism to the members of an open cover of its target. Let $D$ be a $J$-diagram of schemes over $S$ whose structure maps have $P$, with arbitrary arrows over $S$. Take an open cover of $S$ indexed by a thin category (at most one arrow between any two indices) small in the universe of the schemes. Its transition maps are open immersions over $S$, and the cover is locally directed: each point of a pairwise overlap lifts to a common refining chart. Suppose all transition maps have $P$ and pullback along them preserves colimits of shape $J$ in the corresponding categories over the charts. For each chart choose a colimit cocone for the restriction of $D$. The cocone obtained by gluing these local colimits is a colimit of $D$.

## Idea

To specify a map out of the glued object is to specify its restrictions on the cover. The local colimit property determines those maps, and compatibility makes them glue.

## Statements

- [Colimits glued over a cover](statement.md) — `AlgebraicGeometry.Scheme.Cover.ColimitGluingData.isColimitGluedCocone`.
