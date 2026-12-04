# Finite CW B(n) homology is finitely generated graded projective

For every finite p-local CW spectrum X and $n>0$, $B(n)_*X$ is a finitely generated graded projective R-module.

## Proof sketch

Induct on total mod-p homology dimension. For the cell i and cofiber Y, use the spherical dichotomy. If B_*i=0, the exact sequence $0\to B_*X\to B_*Y\to R[d+1]\to0$ splits because the last term is free. If B_*i is injective, $0\to R[d]\to B_*X\to B_*Y\to0$ splits because the quotient is projective by induction. The acyclic base and sphere coefficient comparison are immediate. No arbitrary basis lift is used.

## Depends on

- [The BP height-quotient spectrum P(n)](../../../../chromatic-localization-and-calculation/chromatic-methods/chromatic-comparison-lemmas/chromatic-layers-and-coefficients/bp-height-quotient-spectrum.md)

## Proof depends on

- [A spherical B(n) homology map is injective or zero](sphere-b-homology-monic-or-zero.md)
- [Finite mod-p acyclicity kills B(n) and K(n) homology](finite-mod-p-acyclic-height-homology.md)
- [A lowest mod-p homology class removes one finite cell](finite-lowest-mod-p-spherical-cell-removal.md)

## Sources

- D.C.Johnson and W.S.Wilson, BP Operations and Morava’s Extraordinary K-Theories, Math.Z.144 (1975), 55–75 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/jw-morava.pdf), Corrected projectivity-only use of the Lemma 3.5 cofiber cases, pp65–66.
