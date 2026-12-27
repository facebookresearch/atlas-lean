# A polynomial substitution for Hadamard’s gap theorem

In the gap-series argument take a gap ratio $\lambda>1$ and choose a positive integer $p$ with $(p+1)/p<\lambda$. Write $D(a,t)$ for the open disc of center $a$ and radius $t$. Set $g(w)=\tfrac12(1+w)w^p$. On $|w|\le1$ one has $|g(w)|<1$ except at $w=1$, where $g(1)=1$. For each $\delta>0$ there is an $\varepsilon>0$ for which

$$g(D(0,1+\varepsilon))\subset D(0,1)\cup D(1,\delta).$$

## Depends on

- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md): the coefficients are complex numbers.
- [Open unit disc](../../geometric-function-theory/riemann-mapping-theorem/unit-disk.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the other discs also use strict radius inequalities.
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md): the complex norm is the modulus.

## Proof depends on

- [Midpoints of distinct $\ell^p$ unit vectors in $\mathbb{R}^2$ have norm less than one](../../../banach-spaces/sequence-spaces/geometry-of-finite-dimensional-p-spaces/pi-lp-two-strict-convex.md): use the Euclidean norm on the complex plane for the unit vectors $1$ and $w$.
- [Polynomial Map continuous](../../../../AlgebraicGeometry/varieties-and-projective-geometry/real-algebraic-geometry/semialgebraic-triviality/polynomial-map-continuous.md): in real coordinates the substitution is a polynomial map, so the preimage of the union of the two discs is open.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): the closed unit disc in that preimage is compact.

## Expansion

- Prove that $g$ maps the closed unit disc onto a compact subset of $D(0,1)\cup D(1,\delta)$ (stated without proof in Boas, 2015, p. 9).
- Prove that if a continuous map $h\colon\mathbb C\to\mathbb C$ sends the closed unit disc into an open set $V$, then $h(D(0,1+\varepsilon))\subset V$ for some $\varepsilon>0$ (used without proof in Boas, 2015, p. 9).

Attach the compact-neighborhood step on p. 9: the open preimage of the indicated union contains the closed unit disc and hence contains a slightly larger concentric disc.

## Sources

- Harold P. Boas, [*Theory of Functions of a Complex Variable II*](https://haroldpboas.gitlab.io/courses/618-2015a/notes.pdf#page=9), Math 618, notes updated April 30, 2015, p. 9, “Mordell’s 1927 proof of Hadamard’s gap theorem,” paragraphs introducing the polynomial and explaining its image near the closed unit disc.
