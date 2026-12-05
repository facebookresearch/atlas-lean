# The internal hermitian category of exact functors

For hermitian $(\mathcal C,Q)$ and $(\mathcal D,\Phi)$, equip the stable category $\operatorname{Fun}_{\mathrm{ex}}(\mathcal C,\mathcal D)$ with the form functor $f\mapsto\operatorname{Nat}(Q,\Phi\circ f^{\mathrm{op}})$, where $\operatorname{Nat}$ is the mapping spectrum of spectrum-valued presheaves. This functor is reduced quadratic, with cross effect $\operatorname{Nat}(B_Q,(f,g)^*B_\Phi)$, the mapping spectrum of ordinary bilinear natural transformations. The underlying stable functor category has all natural transformations.

## Construction

Mapping spectra out of Q preserve finite exact limits. Expand Φ on f⊕g by its split cross-effect square and use the plain diagonal/bilinear adjunction to identify the cross term. Reducedness follows from Φ(0)=0; the exact remainder of Φ gives the quadratic remainder. The construction of the full internal category retains all natural-transformation coherences.

## Depends on

- [Hermitian infinity-categories](../duality-and-forms/hermitian-infinity-category.md)
- [Characterization by bilinear cross effect and exact remainder](../quadratic-structures/quadratic-functor-characterization.md)
- [Stable Infinity Category](../../../../Topology/not-yet-classified/stable-infinity-category-models/stable-infinity-category.md)
- [The category of spectra](../../../../Topology/algebraic-topology/stable-homotopy-theory/spectra.md)

## Proof depends on

- [The bilinear–quadratic diagonal adjunction](../quadratic-structures/bilinear-quadratic-diagonal-adjunction.md)

## Expansion

1. Polarize the induced map on spectral natural transformation objects by using the product decomposition of the direct sum of functors. Identify the mixed term with bilinear natural transformations and check its naturality for noninvertible transformations of exact functors.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories I: Foundations, Selecta Mathematica 29, article 10 (2023), DOI 10.1007/s00029-022-00758-2 — [publication](https://doi.org/10.1007/s00029-022-00758-2). Checked edition: Author version arXiv:2009.07223v3, 27 December 2021; numbered locators and printed pages refer to that edition. Definition 6.2.1 and Proposition 6.2.2 with proof, pp. 121–123.
