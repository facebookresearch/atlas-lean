# Representability by gluing open charts

Fix a size universe and let $F$ be a sheaf of sets of that size on the big Zariski site of schemes of that size. Suppose an index set of that size parametrizes schemes $X_i$ and maps $h_{X_i}→F$, where $h_X$ assigns to $T$ the maps $T→X$. Each chart map is representable by open immersions: pulling it back to a test scheme gives an open subscheme. Suppose also that sections of $F$ come locally from the charts, that is, the map from their coproduct to $F$ is locally surjective. Then the underlying presheaf of $F$ is isomorphic to $h_X$ for some scheme $X$.

## Idea

The chart condition persists after pulling back to a test scheme. Local surjectivity lets sections be checked on those charts, so the sheaf they present comes from a scheme.

## Statements

- [The open chart criterion for representability](the-open-chart-criterion-for-representability.md) — `AlgebraicGeometry.Scheme.LocalRepresentability.isRepresentable`.
