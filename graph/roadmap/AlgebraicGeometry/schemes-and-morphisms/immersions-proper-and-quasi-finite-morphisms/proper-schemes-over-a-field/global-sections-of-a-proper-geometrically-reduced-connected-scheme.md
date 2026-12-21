# Global sections of a proper, geometrically reduced and geometrically connected scheme over a field

Let $k$ be a field and $X$ a scheme proper over $k$ that is geometrically reduced and geometrically
connected over $k$. Then the structure map $k \to H^0(X, \mathcal{O}_X)$ is an isomorphism, that
is, $H^0(X, \mathcal{O}_X) = k$.

## Depends on

- [Geometrically irreducible morphisms are geometrically connected](../../schemes-and-varieties-over-a-field/geometric-properties-of-schemes-over-a-field/geometrically-connected.md),
  for geometric connectedness (Mathlib's `AlgebraicGeometry.GeometricallyConnected`)

## Proof depends on

Its proof uses the inputs listed under Expansion.

## Expansion

This node is still to be broken down. A good expansion states and links, following the proof of
Stacks, Lemma 33.9.3, for $A = H^0(X, \mathcal{O}_X)$:

- that $A$ is a finite dimensional $k$-algebra, by the finiteness of the cohomology of a coherent
  module on a scheme proper over a Noetherian ring (Stacks, Lemma 30.19.2, Tag 02O6);
- that $A$ is then a product of Artinian local $k$-algebras, one for each connected component of $X$
  (Stacks, Lemma 33.9.3, item 2), and a product of finite field extensions $k_i$ of $k$ when $X$ is
  reduced (item 3);
- that flat base change gives $A \otimes_k \bar k = H^0(X_{\bar k}, \mathcal{O}_{X_{\bar k}})$
  (Stacks, Lemma 30.5.2, Tag 02KH), so that each $k_i$ is separable over $k$ when $X$ is
  geometrically reduced (item 4), and $A \otimes_k \bar k$ is a local ring when $X$ is geometrically
  connected (item 5);
- that a finite separable field extension $k_1/k$ for which $k_1 \otimes_k \bar k$ is local is $k$
  itself, as $k_1 \otimes_k \bar k$ is a product of $[k_1 : k]$ copies of $\bar k$ (item 7).

## Sources

- The Stacks Project, read online at <https://stacks.math.columbia.edu> on 12 December 2026:
  Lemma 33.9.3, item 7, and its proof (Tag 0BUG), <https://stacks.math.columbia.edu/tag/0BUG>, with
  Lemma 30.19.2 (Tag 02O6), <https://stacks.math.columbia.edu/tag/02O6>.
