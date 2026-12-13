# Global sections of a proper, geometrically reduced and geometrically connected scheme over a field

Let $k$ be a field and $X$ a scheme proper over $k$ that is geometrically reduced and geometrically
connected over $k$. Then the structure map $k \to H^0(X, \mathcal{O}_X)$ is an isomorphism, that
is, $H^0(X, \mathcal{O}_X) = k$.

Write $A = H^0(X, \mathcal{O}_X)$. Then $A = k_1$ is a field, finite over $k$
([Global sections of a proper scheme over a field split along its connected components](global-sections-split-along-connected-components.md),
[Global sections of a proper reduced scheme over a field](global-sections-of-a-proper-reduced-scheme.md)),
and the extension $k_1/k$ is separable
([Global sections of a proper geometrically reduced scheme over a field are separable](separable-global-sections-of-a-geometrically-reduced-scheme.md))
and geometrically irreducible
([Global sections of a proper geometrically connected scheme over a field](global-sections-of-a-geometrically-connected-proper-scheme.md)).
For an algebraic closure $\bar k$ of $k$, the algebra $k_1 \otimes_k \bar k$ is then a product of
$[k_1 : k]$ copies of $\bar k$
([Splitting of a separable extension over a separably closed field](../../../FieldTheory/extensions-and-closure/separable-extensions-over-separably-closed-field/sep-closed-alg-equiv.md),
[Number of embeddings into a separably closed field](../../../FieldTheory/extensions-and-closure/separable-extensions-over-separably-closed-field/alg-hom-card-eq-finrank-of-is-sep-closed.md)),
so $k_1 = k$.

## Depends on

- [Geometrically irreducible morphisms are geometrically connected](../geometric-properties-of-schemes-over-a-field/geometrically-connected.md),
  for geometric connectedness (Mathlib's `AlgebraicGeometry.GeometricallyConnected`)

## Proof depends on

- [Global sections of a proper scheme over a field split along its connected components](global-sections-split-along-connected-components.md),
  for the single factor of $A$
- [Global sections of a proper reduced scheme over a field](global-sections-of-a-proper-reduced-scheme.md),
  for $A = k_1$ a finite field extension of $k$
- [Global sections of a proper geometrically reduced scheme over a field are separable](separable-global-sections-of-a-geometrically-reduced-scheme.md),
  for the separability of $k_1/k$
- [Global sections of a proper geometrically connected scheme over a field](global-sections-of-a-geometrically-connected-proper-scheme.md),
  for the geometric irreducibility of $k_1$
- [Splitting of a separable extension over a separably closed field](../../../FieldTheory/extensions-and-closure/separable-extensions-over-separably-closed-field/sep-closed-alg-equiv.md),
  for $k_1 \otimes_k \bar k$ as a product of copies of $\bar k$
- [Number of embeddings into a separably closed field](../../../FieldTheory/extensions-and-closure/separable-extensions-over-separably-closed-field/alg-hom-card-eq-finrank-of-is-sep-closed.md),
  for the number $[k_1 : k]$ of copies

## Sources

- The Stacks Project, read online at <https://stacks.math.columbia.edu> on 12 December 2026:
  Lemma 33.9.3, item 7, and its proof (Tag 0BUG), <https://stacks.math.columbia.edu/tag/0BUG>, with
  Lemma 30.19.2 (Tag 02O6), <https://stacks.math.columbia.edu/tag/02O6>.
