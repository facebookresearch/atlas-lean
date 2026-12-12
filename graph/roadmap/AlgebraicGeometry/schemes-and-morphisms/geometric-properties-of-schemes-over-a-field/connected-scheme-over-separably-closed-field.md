# A connected scheme over a separably closed field is geometrically connected

Let $k$ be a separably closed field and $X$ a scheme over $k$. Then $X$ is geometrically connected
over $k$, that is, $X \times_k \operatorname{Spec} K$ is connected for every field extension $K/k$,
if and only if $X$ is connected.

## Depends on

- [Geometrically irreducible morphisms are geometrically connected](geometrically-connected.md),
  for geometric connectedness (Mathlib's `AlgebraicGeometry.GeometricallyConnected`)

## Proof depends on

- [Geometric connectedness of affine schemes](geometrically-connected-spec-iff.md), for
  $\operatorname{Spec} K$ geometrically connected over $k$ once the $k$-algebra $K$ is
- Its other inputs are listed under Expansion.

## Expansion

This node is still to be broken down. A good expansion states and links:

- that over a separably algebraically closed field $k$, a $k$-algebra is geometrically connected
  exactly when its spectrum is connected (Stacks, Lemma 10.48.4, Tag 037U); so every field extension
  $K$ of $k$ is geometrically connected over $k$;
- that for schemes $Z$ and $X$ over a field $k$ with $Z$ geometrically connected, the projection
  $Z \times_k X \to X$ induces a bijection between connected components (Stacks, Lemma 33.7.4,
  Tag 0385), applied to $Z = \operatorname{Spec} K$.

Together these give the bijection between the connected components of $X_K$ and of $X$ for every
field extension $K/k$ (Stacks, Lemma 33.7.6), and the statement follows.

## Sources

- The Stacks Project, read online at <https://stacks.math.columbia.edu> on 12 December 2026:
  Lemma 33.7.6 (Tag 0363), <https://stacks.math.columbia.edu/tag/0363>, the statement and its
  proof, through Lemma 10.48.4 (Tag 037U), <https://stacks.math.columbia.edu/tag/037U>, Lemma 33.7.5
  (Tag 0386), <https://stacks.math.columbia.edu/tag/0386>, and Lemma 33.7.4 (Tag 0385),
  <https://stacks.math.columbia.edu/tag/0385>.
