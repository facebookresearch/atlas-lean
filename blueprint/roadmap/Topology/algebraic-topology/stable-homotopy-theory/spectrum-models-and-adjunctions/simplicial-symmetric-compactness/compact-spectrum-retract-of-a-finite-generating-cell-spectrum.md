# A compact spectrum retracts onto finite generating cells

If X is infinity-compact in Sp_U, then X is a retract of a finite generating-cell spectrum, and hence of a finite sphere-cell spectrum. No bounded-below assumption on X is required.

## Proof sketch

Choose an actual generating-cell replacement $C\to X$. The finite
subcomplexes form a small filtered poset, direct by the finite cell
count. Its colimit computes $C$ in the stable localization. Since $C$
is compact, the identity component in $\operatorname{Map}(C,C)$
comes from a map $C\to C_j$ into some finite stage: apply components
to the mapping-space comparison (components preserve colimits). Its
composite with $C_j\to C$ is the identity in the homotopy category.
Transport that retraction across $C\simeq X$ and use the attachment
comparison to identify the finite stage as a finite sphere-cell spectrum.

## Depends on

- [The category of spectra](../../spectra.md)
- [Kappa-compact object in an infinity-category](../../../../../CategoryTheory/accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/kappa-compact-object.md)
- [Finite spectra](../../finite-spectra.md)

## Proof depends on

- [Every spectrum has a generating-cell replacement](every-spectrum-has-a-generating-cell-replacement.md)
- [Cell spectra are filtered unions of finite subcomplexes](generating-cell-spectra-are-filtered-unions-of-finite-subcomplexes.md)
- [Ordinary filtered symmetric-spectrum colimits are derived](ordinary-filtered-symmetric-spectrum-colimit-is-derived.md)
- [The homotopy cofiber of a generating cell attachment](generating-cell-attachment-homotopy-cofiber.md)
- [The chosen symmetric-spectrum localization is stable](chosen-symmetric-spectrum-localization-is-stable.md)

## Expansion

Transport the finite-stage retraction across cellular replacement.

## Sources

- Hovey, Shipley and Smith, Symmetric spectra, Journal of the American Mathematical Society 13 (2000),149–208 — [published source](https://doi.org/10.1090/S0894-0347-99-00320-3), Lemma 3.2.11 and Corollary 3.4.6, with the factorization construction on pp. 175–177.
- Jacob Lurie, Higher Topos Theory, Annals of Mathematics Studies 170, PUP (2009), corrected author edition 2 August 2012 — [published source](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Definition 5.3.4.5, the mapping-space definition of compactness used for filtered colimit factorization.
- Elmendorf, Kriz, Mandell and May, Rings, Modules, and Algebras in Stable Homotopy Theory, Mathematical Surveys and Monographs 47, AMS (1997) — [published source](https://www.math.uchicago.edu/~may/BOOKS/EKMM.pdf), III Lemma 2.3 and Theorem 7.9 converse, cellular proof companion.
