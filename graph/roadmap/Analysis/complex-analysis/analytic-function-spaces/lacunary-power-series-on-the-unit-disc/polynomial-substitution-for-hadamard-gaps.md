# A polynomial substitution for Hadamard’s gap theorem

For a positive integer $p$, let $P_p(w)=\tfrac12 w^p(1+w)$ for $w\in\mathbb C$. Write $D(a,s)=\{z\in\mathbb C:|z-a|<s\}$. Then $P_p$ maps $D(0,1)$ into $D(0,1)$. Moreover, for each $\varepsilon>0$ there is an $r>1$ such that

$$
P_p\bigl(D(0,r)\bigr)\subseteq D(0,1)\cup D(1,\varepsilon).
$$

## Depends on

- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): the coefficients are complex numbers.
- [Open unit disc](../../geometric-function-theory/riemann-mapping-theorem/unit-disk.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the other discs also use strict radius inequalities.
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md): the complex norm is the modulus.

## Proof depends on

- [Midpoints of distinct $\ell^p$ unit vectors in $\mathbb{R}^2$ have norm less than one](../../../banach-spaces/sequence-spaces/geometry-of-finite-dimensional-p-spaces/pi-lp-two-strict-convex.md): use the Euclidean norm on the complex plane for the unit vectors $1$ and $w$.
- [Polynomial Map continuous](../../../../AlgebraicGeometry/not-yet-classified/semialgebraic-triviality/polynomial-map-continuous.md): in real coordinates the substitution is a polynomial map, so the preimage of the union of the two discs is open.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): the closed unit disc in that preimage is compact.

## Expansion

Attach the fact that an open neighborhood of the closed unit disc contains a concentric open disc of radius greater than one, as used in Ash–Novinger’s proof of Lemma 4.9.4 (p. 39).

## Sources

- Robert B. Ash and W. P. Novinger, *Complex Variables*, second edition (authors’ 2004 electronic text), chapter 4, §4.9, Lemma 4.9.4, p. 39. [Original chapter on Ash’s Illinois faculty site](https://faculty.math.illinois.edu/~r-ash/CV/CV4.pdf); [copy read: Internet Archive capture of 3 October 2022](https://web.archive.org/web/20221003075635id_/https://faculty.math.illinois.edu/~r-ash/CV/CV4.pdf).
