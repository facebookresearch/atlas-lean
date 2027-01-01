# Connected components of a product with a geometrically connected scheme

Let $k$ be a field and let $Z$ and $X$ be schemes over $k$. Suppose that $Z$ is geometrically
connected over $k$: for every field extension $L/k$, the scheme $Z \times_k \operatorname{Spec} L$
is nonempty and connected. Then the projection $Z \times_k X \to X$ induces a bijection

$$
\pi_0(Z \times_k X) \longrightarrow \pi_0(X),
$$

where $\pi_0$ denotes the set of connected components of the underlying topological space.
There is no connectedness or nonemptiness assumption on $X$.

## Depends on

- [Geometrically irreducible morphisms are geometrically connected](geometrically-connected.md),
  for geometric connectedness (Mathlib's `AlgebraicGeometry.GeometricallyConnected`)
- [Connected sets](../../../../Topology/general-topology/connectedness/connected-sets/connected-sets.md)

## Proof depends on

- [Openness after every base change](../../immersions-proper-and-quasi-finite-morphisms/universally-open-morphisms/openness-after-every-base-change.md), for universal openness
- [Morphisms to the spectrum of a field are universally open](../morphisms-to-the-spectrum-of-a-field-are-universally-open.md),
  for $Z \to \operatorname{Spec} k$ and its base change to $X$
- [Connected components under an open geometrically connected morphism](connected-components-under-an-open-geometrically-connected-morphism.md),
  for the projection $Z \times_k X \to X$

## Sources

- The Stacks Project, Lemma 33.7.4 (Tag 0385), recorded as read online on 12 December 2026.
