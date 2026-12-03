# Finite spectra of every chromatic type

For every prime $p$ and every integer $n\ge0$ there is a nonzero
finite $p$-local spectrum of type $n$. Consequently, inside the
finite $p$-local spectra, the full subcategory on type at least
$n+1$ is a proper subcategory of the one on type at least $n$.

## Proof sketch

The finite periodic witness of type $n$ already supplies a spectrum
in the difference. Its cofiber also gives a concrete way to pass
from a type-$n$ witness to a type-$(n+1)$ witness: the long exact
$K(n)$-homology sequence gives vanishing because the self-map acts
invertibly. All lower heights vanish too. The source has nonzero
$K(n+1)$-homology by monotonicity, and a nilpotent endomorphism of
that nonzero graded module is not invertible. The exact sequence
therefore gives nonzero $K(n+1)$-homology on the cofiber. At height
zero this construction is the mod-$p$ Moore spectrum, obtained
from multiplication by $p$ on the $p$-local sphere.

## Depends on

- [Chromatic type](chromatic-type.md)

## Proof depends on

- [A finite type representative with a periodic self-map](vn-self-map-existence-witness.md), for the independent witnesses.
- [Finite-spectrum Morava K-detection is monotone](chromatic-localization-and-calculation/chromatic-methods/finite-spectra-and-height-support/finite-spectrum-morava-rank-monotonicity.md), for the cofiber construction.

## Sources

- Jacob Lurie, [*Thick Subcategories*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture26.pdf), Lecture 26, Remark 9 (strictness and representatives).
- Jacob Lurie, [*The Periodicity Theorem*](https://people.math.harvard.edu/~lurie/252xnotes/Lecture27.pdf), Lecture 27, the cofiber argument preceding Definition 1, and Proposition 12.
- D. C. Ravenel, [*Nilpotence and Periodicity in Stable Homotopy Theory*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/nilpb2026.pdf), Princeton University Press, 1992, Corollary 2.3.5, for the type of the cofiber.
