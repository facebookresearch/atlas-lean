# The topological enrichment of EKMM modules

For EKMM $R$-modules $M,N$, give the morphism set $\mathscr M_R(M,N)$ the source's compactly generated subspace topology on the compatible maps of underlying spectra. Spectrum mapping spaces are subspaces of the product of the compactly generated function spaces on the prespectrum levels. The $S$-module and $R$-linearity conditions are equalizer conditions in those mapping spaces. These mapping spaces, with the identity points and composition of maps, form a topological enrichment of $\mathscr M_R$.

## Proof sketch

The source constructs continuous mapping spaces for prespectra and spectra. Write the $S$-module and then $R$-module morphism spaces as equalizers of the two action-compatibility maps. Restrict the continuous composition maps and identity points to these equalizers. The ordinary module composition laws are exactly the enriched category laws.

## Depends on

- [Ekmm r module category](ekmm-r-module-category.md)
- [Compactly generated enriched category](../../../../CategoryTheory/enriched-categories/topological-categories/compactly-generated-enriched-category.md)
- [Compact open k mapping space](../../../compactness/compactly-generated-spaces/compact-open-k-mapping-space.md)
- [Compactly generated colimits](../../../compactness/compactly-generated-spaces/compactly-generated-colimits.md)

## Proof depends on

- [Compactly generated exponential law](../../../compactness/compactly-generated-spaces/compactly-generated-exponential-law.md)

## Expansion

Represent the actual levelwise EKMM prespectrum/spectrum mapping spaces and the unit/action compatibility equalizers used by the source. Preserve the fixed-universe compact-generation comparison. The native generic EnrichedCategory constructor supplies the data format, rather than this model-specific enrichment proof.

## Sources

- A. D. Elmendorf, I. Kriz, M. A. Mandell and J. P. May, Rings, Modules, and Algebras in Stable Homotopy Theory, Mathematical Surveys and Monographs 47, AMS, 1997. — [checked source](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf), VII Section 2, pp. 130–132, mapping topologies and equalizer argument preceding (2.7).
