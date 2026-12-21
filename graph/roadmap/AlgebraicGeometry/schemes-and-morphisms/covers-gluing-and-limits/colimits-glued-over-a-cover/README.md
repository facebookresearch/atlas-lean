# Colimits glued over a cover

Fix a scheme $S$, an index category $J$, and a property $P$ of scheme morphisms containing identities and stable under composition and base change. Assume $P$ is Zariski-local on the target: it can be tested after restricting a morphism to the members of an open cover of its target. For a scheme $T$, write $\mathcal C_P(T)$ for the full subcategory of schemes over $T$ whose structure maps have $P$; its arrows are all morphisms over $T$ between those objects. Let $D$ be a diagram of shape $J$ in $\mathcal C_P(S)$. Take an open cover of $S$ indexed by a thin category (at most one arrow between any two indices) small in the universe of the schemes. Its transition maps are open immersions over $S$, and the cover is locally directed: each point of a pairwise overlap lifts to a common refining chart. Suppose every transition $U_i→U_j$ has $P$ and the pullback functor from $\mathcal C_P(U_j)$ to $\mathcal C_P(U_i)$ preserves colimits of shape $J$. For each chart $U_i$, choose a colimit cocone in $\mathcal C_P(U_i)$ for the restriction of $D$. Gluing those cocones gives a colimit cocone for $D$ in $\mathcal C_P(S)$.

## Idea

To specify a map out of the glued object is to specify its restrictions on the cover. The local colimit property determines those maps, and compatibility makes them glue.

## Statements

- [Colimits glued over a cover](statement.md) — `AlgebraicGeometry.Scheme.Cover.ColimitGluingData.isColimitGluedCocone`.
