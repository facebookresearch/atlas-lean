# Tensor functors preserving connective almost perfect objects preserve the stated localizations

For a noetherian spectral stack X, a connective commutative ring spectrum R, and a
symmetric monoidal functor F:D_qc(X)→D(R) preserving connective and almost perfect
objects, F preserves cohomologically bounded-above compact localizations of connective
almost finitely presented algebras.

## Proof sketch

Realize a localization by the complement of a finitely presented closed immersion. The
source transfers the corresponding module categories through F and compares local
cohomology. Supported-module generation and the localization-vanishing lemma identify
F(Γ_Z A) with Γ_(F(Z))F(A), so the localization triangle and its universal property are
preserved.

## Depends on

- [Compact localization of a commutative algebra object](compact-localization-of-commutative-algebra.md)
- [Pseudo-coherent quasi-coherent complex on a spectral prestack](../noetherian-reconstruction-and-descent/pseudo-coherent-spectral-complex.md)
- [Connective quasi-coherent complex in spectral geometry](../spectral-modules-and-quasi-coherent-sheaves/connective-spectral-quasi-coherent-complex.md)

## Proof depends on

- [A localization that kills a quotient kills all supported spectral modules](../noetherian-reconstruction-and-descent/localization-vanishing-on-supported-spectral-modules.md)

## Expansion

- The source also uses noetherian supported-coherent generation and the spectral relative-Spec/module comparison; keep those source-qualified inputs in the shared manifest.

## Sources

- Bhargav Bhatt and Daniel Halpern-Leistner, Tannaka duality revisited, Advances in Mathematics (2017), DOI 10.1016/j.aim.2016.08.040; author arXiv 1507.01925v1 — [checked edition](https://arxiv.org/pdf/1507.01925v1), Lemma 5.7 and complete local-cohomology proof.
