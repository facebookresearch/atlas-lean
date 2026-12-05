# Poincaré forms localize when two is invertible

Let $(E,W,D)$ be a $\mathbb Z[1/2]$-linear exact category with weak equivalences and duality. Assume that $(E,W)$ is homotopically sound and that $E_\infty=E[W^{-1}]$ is stable. For the induced duality on $E_\infty$ and its symmetric Poincaré structure $Q_D^s$, the natural map $|\operatorname{Poi}(E,W,D)|\to\operatorname{Pn}(E_\infty,Q_D^s)$ is an equivalence.

## Proof sketch

Apply Quillen's Theorem B to the form-to-core comparison. Path objects replace the weak maps to an object $X$ by trivial deflations. Realizing the resulting form right fibration computes a sifted colimit; inverting two identifies fixed points with orbits for the group objects in that calculation. The diagonal is cofinal in the two-variable comparison, and the fibrant/cofibrant fraction formula then identifies the mapping space with $\operatorname{Map}_{E_\infty}(X,DX)$, compatibly with transposition and the Poincaré locus.

## Depends on

- [Exact and DG categories with weak duality](exact-and-dg-duality-with-weak-equivalences.md)
- [Homotopically sound exact categories](generic-homotopically-sound-exact-category.md)
- [The ordinary-to-derived Grothendieck–Witt comparison map](ordinary-exact-grothendieck-witt-comparison-map.md)
- [Poincare objects](../poincare-object.md)
- [The Tate spectrum of a finite group action](../../../../Topology/algebraic-topology/stable-homotopy-theory/stable-structure/stable-limits-and-exactness/tate-spectrum.md)

## Proof depends on

- [Quillen’s Theorem B](../../algebraic-k-theory/exact-categories-and-s-constructions/quillen-theorem-b.md)

## Expansion

1. Compare the comma categories over weak equivalences via the path-object base-change construction in the proof of B.2.6. Use the fractions description of the localized mapping spaces and the sifted-colimit calculation for the inverse-two group objects to identify the form fibres.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1 — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Proposition B.2.6 with complete proof, pp. 145–146.
