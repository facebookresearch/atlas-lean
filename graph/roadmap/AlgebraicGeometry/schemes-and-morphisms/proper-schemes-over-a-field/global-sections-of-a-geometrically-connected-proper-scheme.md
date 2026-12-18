# Global sections of a proper geometrically connected scheme over a field

Let $k$ be a field and $X$ a scheme proper over $k$ that is geometrically connected over $k$, and
write $A = H^0(X, \mathcal{O}_X)$. Then $A$ is geometrically irreducible over $k$:
$\operatorname{Spec}(A \otimes_k K)$ is irreducible for every field extension $K$ of $k$.

## Depends on

- [Geometrically irreducible morphisms are geometrically connected](../geometric-properties-of-schemes-over-a-field/geometrically-connected.md),
  for geometric connectedness and geometric irreducibility (Mathlib's
  `AlgebraicGeometry.GeometricallyConnected` and `AlgebraicGeometry.GeometricallyIrreducible`)

## Proof depends on

- [Flat base change for the pushforward of a quasi-coherent module](../sheaves-of-modules-on-schemes/base-change-morphisms-for-sheaves-of-modules-ove/flat-base-change-for-quasi-coherent-modules.md),
  for $A \otimes_k \bar k = H^0(X_{\bar k}, \mathcal{O}_{X_{\bar k}})$
- [Global sections of a proper scheme over a field split along its connected components](global-sections-split-along-connected-components.md),
  for $H^0(X_{\bar k}, \mathcal{O}_{X_{\bar k}})$ as an Artinian local ring

## Sources

- The Stacks Project, read online at <https://stacks.math.columbia.edu> on 13 December 2026:
  Lemma 33.9.3, item 5, and its proof (Tag 0BUG), <https://stacks.math.columbia.edu/tag/0BUG>,
  with Lemma 30.5.2 (Tag 02KH), <https://stacks.math.columbia.edu/tag/02KH>.
