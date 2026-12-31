# Generators and arc permutations classify Haar rotations

On the circle $\mathbb T=\mathbb R/\mathbb Z$ with Haar probability $m$, let $R_a(x)=x+a$ for $a\in\mathbb T$. An angle is rational if it has a rational representative. Its reduced denominator is the positive denominator of that representative in lowest terms, independent of the representative.

The rotations $R_a$ and $R_{a'}$ are isomorphic modulo null sets if and only if one of the following holds:

1. Both angles are irrational, with $a'\in\{a,-a\}$ in $\mathbb T$.
2. Both angles are rational and have the same reduced denominator.

An isomorphism modulo null sets uses two measure-preserving maps that are inverse almost everywhere and intertwine the rotations almost everywhere in both directions. In the cases above one can choose a measure-preserving measurable bijection with measurable inverse that intertwines the rotations everywhere.

For equal angles take the identity, and for opposite angles take $x\mapsto-x$. For rational angles $a=p/q$ and $a'=p'/q$ in lowest terms, $q=1$ gives two identity rotations. For $q>1$, let $r=p'p^{-1}\bmod q$, with the inverse taken modulo $q$. Using representatives in $[0,1)$, a conjugacy from $R_a$ to $R_{a'}$ is

$$
H(j/q+s)=\frac{(rj)\bmod q}{q}+s,\qquad j\in\{0,\ldots,q-1\},\quad 0\le s < 1/q.
$$

The remainder is in $\{0,\ldots,q-1\}$. The map permutes the half-open arcs $[j/q,(j+1)/q)$ by translations.

## Remarks

The source's claims beyond the statement above. The rotations by $1/5$ and $2/5$ are isomorphic modulo null sets, but no homeomorphism of the circle conjugates them (Benoist and Paulin, E.2.6(1–6), p. 15 (not read; unverified)).

## Depends on

- [Isomorphism modulo null sets](../../kolmogorov-sinai-entropy/is-isomorphic-mod0.md)
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md): use the Borel probability measure on the circle.
- [Measure-preserving maps](../../ergodic-theorems-and-averages/measure-preserving-transformations/transporting-a-measure-exactly.md)

## Proof depends on

- [Rotation eigenvalue groups survive measurable conjugacy](rotation-eigenvalue-groups-survive-measurable-conjugacy.md): compare the orders and generators of the two groups.
- [A conjugacy by a measure-preserving measurable equivalence is an isomorphism modulo null sets](../../kolmogorov-sinai-entropy/is-isomorphic-mod0-of-measurable-equiv.md)
- [Bézout's identity](../../../../RingTheory/factorization-domains/euclidean-domains/bezout.md): the reduced numerators are units modulo $q$ when $q>1$.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): integrate the indicator of $x-y\in E$ in both orders to check reflection invariance for a Borel set $E$.

## Sources

The classification and the explicit conjugacies are derived here.

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), lecture notes (2010), E.2.6(1–6), p. 15, with hints on p. 17 (not read; unverified), for the examples of doubled angles and fifth turns and for the Fourier test for measured conjugacy.
