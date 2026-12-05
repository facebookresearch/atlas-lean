# Stabilizing along the metabolic boundary

For an additive functor $F\colon\mathrm{Cat}^{\mathrm p}_\infty\to\mathrm{Sp}$, let $\delta_F\colon F(\mathcal C,Q)\to\Sigma F(\mathcal C,Q[-1])$ be the connecting map of the metabolic fibre sequence. Define $\operatorname{stab}F(\mathcal C,Q)=\operatorname{colim}_{d\ge0}\Sigma^d F(\mathcal C,Q[-d])$ with transition $\Sigma^d\delta_F(\mathcal C,Q[-d])$. The unit is the inclusion of the zeroth stage. Via the vertex description of $\delta_F$, this is also the colimit of $F\to|FQ|\to|FQ^{(2)}|\to\cdots$ with unshifted iterated $Q$ and transitions induced by the vertex inclusions.

## Construction

Use the spectral Q boundary comparison to identify the two sequential diagrams, retaining the canonical mate and boundary homotopies. Take the sequential colimit in spectra, functorially in (C, Q) and F.

## Depends on

- [The spectral Q realization and metabolic boundary](../grothendieck-witt-delooping/spectral-q-metabolic-boundary.md)
- [Shifting a Poincaré structure](../duality-and-forms/shifted-poincare-structure.md)
- [The split metabolic Poincaré–Verdier sequence](../duality-and-forms/metabolic-split-poincare-verdier-sequence.md)
- [The category of spectra](../../../../Topology/algebraic-topology/stable-homotopy-theory/spectra.md)

## Expansion

1. Construct the transition as the shifted boundary of the metabolic fibre sequence and compare it to the vertex map of the unshifted Q realization. Iterate this identification to compare the diagrams before taking their colimit.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1 — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Definition 3.6.15 and its preceding discussion, p. 93.
