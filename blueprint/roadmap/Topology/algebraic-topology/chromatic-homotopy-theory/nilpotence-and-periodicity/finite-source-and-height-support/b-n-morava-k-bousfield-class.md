# The B(n) and K(n) Bousfield classes agree

For every finite \(n\ge0\), \(\langle B(n)\rangle=\langle K(n)\rangle\), where \(B(n)=v_n^{-1}P(n)\) and \(v_0=p\).

## Proof sketch

For a finite cell subcomplex F, the published base-change and basis-lifting input identifies \(B(n)_*F\otimes_{B(n)_*}K(n)_*\) with \(K(n)_*F\). Filter an arbitrary spectrum by finite subcomplexes. If its B(n)-homology vanishes, base change and colimits show that its K(n)-homology vanishes. In the reverse direction each finite K(n)-homology image dies at a later finite stage. The fiber of that finite-stage inclusion has surjective K(n)-homology onto the source; basis lifting gives the analogous B(n)-surjectivity. Thus each B(n)-homology image dies too. This uses the finite base-change theorem and the actual filtered cell model; it is not a faithfulness assertion for arbitrary modules over a localized polynomial ring.

## Depends on

- [bp height quotient spectrum](../../chromatic-localization-and-calculation/chromatic-methods/chromatic-comparison-lemmas/chromatic-layers-and-coefficients/bp-height-quotient-spectrum.md)
- [morava k theory](../../morava-k-theory.md)
- [chromatic localization](../../chromatic-localization.md)

## Proof depends on

- [b n finite spectrum base change](../../chromatic-localization-and-calculation/chromatic-methods/finite-spectra-and-height-support/b-n-finite-spectrum-base-change.md)
- [Canonical finite-spectrum compactness](../../../stable-homotopy-theory/duality-and-compactness/finite-spectrum-compactness.md)

## Expansion

The finite-spectrum base-change and natural-surjectivity dependency retains its operation/model proof frontier. Supply a settled proof of that comparison; an arbitrary algebraic basis lift is insufficient.

## Sources

- D. C. Ravenel, Localization with respect to certain periodic homology theories, American Journal of Mathematics 106 (1984), 351–414. — [checked source](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mypapers/loc.pdf), Theorem 2.1(a), and the finite-fiber/basis-lifting proof, printed p. 361.
- M. J. Hopkins and J. H. Smith, Nilpotence and stable homotopy theory II, Annals of Mathematics 148 (1998), 1–49. — [checked source](https://doi.org/10.2307/120991), Proposition 1.3, printed p. 11.
