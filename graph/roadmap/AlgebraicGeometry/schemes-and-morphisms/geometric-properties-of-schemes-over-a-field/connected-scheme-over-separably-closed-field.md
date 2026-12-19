# A connected scheme over a separably closed field is geometrically connected

Let $k$ be a separably closed field and $X$ a scheme over $k$. Then $X$ is geometrically connected
over $k$, that is, $X \times_k \operatorname{Spec} K$ is connected for every field extension $K/k$,
if and only if $X$ is connected.

Following the Stacks proof of Lemma 33.7.6, for a field extension $K/k$: $K$ is geometrically connected
over $k$, as $k$ is separably algebraically closed (Lemma 10.48.4); hence $Z = \operatorname{Spec} K$ is
geometrically connected over $k$ (Lemma 33.7.5); since $X_K = Z \times_k X$, the projection
$X_K \to X$ induces a bijection between connected components (Lemma 33.7.4). So $X_K$ is connected
exactly when $X$ is.

## Depends on

- [Geometrically irreducible morphisms are geometrically connected](geometrically-connected.md),
  for geometric connectedness (Mathlib's `AlgebraicGeometry.GeometricallyConnected`)

## Proof depends on

- [Geometric connectedness of affine schemes](geometrically-connected-spec-iff.md), for
  $\operatorname{Spec} K$ geometrically connected over $k$ once the $k$-algebra $K$ is
- [Over a separably closed field, an algebra is geometrically connected exactly when its spectrum is connected](geometrically-connected-algebra-over-separably-closed-field.md),
  for $K$ geometrically connected over $k$
- [A product with a geometrically connected scheme has the same connected components](connected-components-of-a-product-with-a-geometrically-connected-scheme.md),
  for the bijection between the connected components of $X_K$ and of $X$

## Remarks

Together these give the bijection between the connected components of $X_K$ and of $X$ for every
field extension $K/k$ (Stacks, Lemma 33.7.6), and the statement follows.

## Sources

- The Stacks Project, read online at <https://stacks.math.columbia.edu> on 12 December 2026:
  Lemma 33.7.6 (Tag 0363), <https://stacks.math.columbia.edu/tag/0363>, the statement and its
  proof, through Lemma 10.48.4 (Tag 037U), <https://stacks.math.columbia.edu/tag/037U>, Lemma 33.7.5
  (Tag 0386), <https://stacks.math.columbia.edu/tag/0386>, and Lemma 33.7.4 (Tag 0385),
  <https://stacks.math.columbia.edu/tag/0385>.
