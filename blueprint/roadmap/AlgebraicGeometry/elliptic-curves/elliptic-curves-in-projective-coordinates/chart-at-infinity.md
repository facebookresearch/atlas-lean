# The chart at infinity of the projective Weierstrass scheme

Let `W` be a Weierstrass
curve over a commutative ring `R`. This is the morphism `Spec B_W → Proj S_W`, for
`B_W = R[z, w] / (h)` the coordinate ring at infinity and `S_W = R[X, Y, Z] / (F)` the
homogeneous coordinate ring: the isomorphism `Spec B_W ≅ Spec (S_W[1 / Y])₀` induced by
`awayYRingEquiv` followed by the inclusion `Proj.awayι` of the basic open set `D₊(Y)`. It is an
open immersion (`isOpenImmersion_chartAtInfinity`) with image `D₊(Y)`
(`opensRange_chartAtInfinity`), over `Spec R` (`chartAtInfinity_projectiveSchemeToSpec`).

## Sources

- J. S. Milne, *Elliptic Curves*, second edition, World Scientific, 2021, author's version <https://jmilne.org/math/Books/EC2.pdf>, Chapter I, §4, p. 34; B. Conrad, *Minimal models for elliptic curves*, 2015, <http://math.stanford.edu/~conrad/papers/minimalmodel.pdf>, §2, (2.1), p. 2.
