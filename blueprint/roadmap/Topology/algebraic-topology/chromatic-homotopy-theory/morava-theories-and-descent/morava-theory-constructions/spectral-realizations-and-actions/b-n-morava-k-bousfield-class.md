# B(n) and K(n) have the same Bousfield class

For every n≥0, ⟨B(n)⟩=⟨K(n)⟩.

## Proof sketch

Base change gives K(n)-acyclicity from B(n)-acyclicity. Conversely, express X as a filtered colimit of finite spectra. If its K(n) homology is zero, each finite-stage image becomes zero at a later stage. Apply base change and basis lifting to the fiber of that finite-stage inclusion; surjectivity in K(n) homology gives surjectivity in B(n) homology. Thus every B(n) finite-stage image also dies, proving B(n)_*X=0.

## Depends on

- [The BP height-quotient spectrum P(n)](../../../chromatic-localization-and-calculation/chromatic-methods/chromatic-comparison-lemmas/chromatic-layers-and-coefficients/bp-height-quotient-spectrum.md)
- [Chromatic localization](../../../chromatic-localization.md)

## Proof depends on

- [Finite-spectrum B(n) homology and K(n) base change](../../../chromatic-localization-and-calculation/chromatic-methods/finite-spectra-and-height-support/b-n-finite-spectrum-base-change.md)
- [Finite spectra are the compact spectra](../../../../stable-homotopy-theory/duality-and-compactness/finite-spectrum-compactness.md)

## Sources

- D. C. Ravenel, Localization with respect to certain periodic homology theories, American Journal of Mathematics 106 (1984), 351–414 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mypapers/loc.pdf), Theorem2.1(a) and its finite-fiber/filtered-colimit proof, pp.361–362.
