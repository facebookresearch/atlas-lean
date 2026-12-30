# Circle rotations up to isomorphism modulo null sets

Write $e(x) = \exp(2\pi i x)$. For $a \in \mathbb R/\mathbb Z$ let $R_a(x) = x + a$ on $\mathbb R/\mathbb Z$ with its [Haar](../../../../MeasureTheory/haar-measure/is-haar-measure.md) probability measure. The rotations $R_a$ and $R_{a'}$ are [isomorphic modulo null sets](../../kolmogorov-sinai-entropy/is-isomorphic-mod0.md) if and only if one of the following holds:

1. $a$ and $a'$ are irrational and $a' = a$ or $a' = -a$ in $\mathbb R/\mathbb Z$;
2. $a$ and $a'$ are rational and have the same denominator in lowest terms.

## Remarks

The source's claims beyond the statement above. The rotations by $1/5$ and $2/5$ are isomorphic modulo null sets, but no homeomorphism of the circle conjugates them (Benoist and Paulin, E.2.6(1–6), p. 15 (not read; unverified)).

## Depends on

- [Isomorphism modulo null sets](../../kolmogorov-sinai-entropy/is-isomorphic-mod0.md)
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)

## Proof depends on

- [Uniqueness of circle Fourier coefficients in $L^2$](../../../../Analysis/harmonic-analysis/fourier-series/fourier-coefficients/uniqueness-of-fourier-coefficients/eq-zero-of-fourier-coeff-eq-zero-lp.md)

## Expansion

A good expansion links:

- a page saying that two systems isomorphic modulo null sets have the same eigenvalues on $L^2$;
- a page saying that the eigenvalues of $R_a$ on $L^2(\mathbb R/\mathbb Z)$ are the numbers $e(ka)$, $k \in \mathbb Z$;
- a page for the isomorphism $x \mapsto -x$ from $R_a$ to $R_{-a}$;
- a page for two rational angles $p/q$ and $p'/q$ in lowest terms: a permutation of the arcs $[j/q, (j+1)/q)$ by translations is an isomorphism from $R_{p/q}$ to $R_{p'/q}$.

It also compares the statement with the exercises cited below.

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), M2 lecture notes, Université Paris-Saclay, 2026–27, E.53(1–5), pp. 166–167 and 174–175 (not read; unverified), for systems with a basis of eigenfunctions.
- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), lecture notes, E.2.6(1–6), p. 15, with hints on p. 17 (not read; unverified), for the examples of doubled angles and fifth turns and for the Fourier test for measured conjugacy.

The main result is derived here.
