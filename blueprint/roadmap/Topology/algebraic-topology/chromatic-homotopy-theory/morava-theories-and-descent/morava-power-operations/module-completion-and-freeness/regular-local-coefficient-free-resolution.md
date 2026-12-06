# Finite-length free resolutions over the Morava coefficient ring

Every graded $E_*$-module admits a graded free resolution of length at
most $n$, where $n$ is the height of the Morava $E$-theory. The free modules
may have arbitrary rank.

## Proof sketch

By even periodicity, work with the two parity modules over the regular
local ring $E_0$ of dimension $n$. The global dimension of $E_0$ is $n$,
so after $n$ free steps the last syzygy is projective; it is free by
Kaplansky’s theorem for local rings, with no finite generation assumption.
Assemble the two resolutions by shifts of $E_*$.

## Depends on

- [Two-periodic homotopy modules of Morava E](../e-modules-and-completion/two-periodic-homotopy-modules.md)

## Proof depends on

- [Global dimension](../../../../../../RingTheory/syzygies-and-resolutions/projective-and-global-dimension/global-dimension.md)
- [Kaplansky’s theorem for projective modules over a commutative local ring](../../../../../../RingTheory/modules/kaplansky-projective-local-free.md)

## Sources

- The Stacks Project, [“Regular rings and global dimension”](https://stacks.math.columbia.edu/tag/00OC), Proposition 10.110.5 and Proposition 10.110.1, and [the all-module global dimension criterion](https://stacks.math.columbia.edu/tag/065T), at revision `a04446e57ec1fbc252a871afcec7752fb2807b14`.
- The Stacks Project, [“Projective modules over a local ring”](https://stacks.math.columbia.edu/tag/058Z), Theorem 10.85.4, at the same revision.
- M. Hovey, [*Some spectral sequences in Morava E-theory*](https://drewkh.folk.ntnu.no/hovey_ss.pdf), author manuscript dated March 1, 2004, equation (2.6), p. 12, for the two-periodic coefficient resolution in this application.
