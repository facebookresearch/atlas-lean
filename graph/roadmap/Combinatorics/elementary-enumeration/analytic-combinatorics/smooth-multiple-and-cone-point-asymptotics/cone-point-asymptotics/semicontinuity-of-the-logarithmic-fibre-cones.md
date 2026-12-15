# Lower semicontinuity on a logarithmic boundary fibre

Let $q=Q\circ\exp$ for a nonzero Laurent polynomial $Q$, and fix $x$ on the boundary of an amoeba-complement component $B$. On the angular torus put $K(y)=K_{q,B}(x+iy)$. If $y_n\to y$ on this torus, each fixed $u\in K(y)$ is in $K(y_n)$ eventually.

The proof fixes a unit $u \in K(y)$. The strong test at $x + iy$ passes in direction $u$, [not only in the inward directions](strong-test-throughout-the-selected-cone.md), so its radius there is positive; [that radius is $1$-Lipschitz along the fibre](strong-hyperbolicity-radius.md), so it stays positive at $x + iy_n$ for all large $n$, and the strong test at $x + iy_n$ passes in direction $u$. Hence [the initial form of $q$ at $x + iy_n$ is hyperbolic](initial-form-between-local-hyperbolicities.md) in direction $u$. The same holds, for the same $n$, at every direction of a neighbourhood of the segment from an inward direction $v$ to $u$, and the directions of hyperbolicity of a homogeneous polynomial fall into [open convex cones](open-hyperbolicity-cone.md); since that segment lies in the set of such directions and meets $v$, the component containing $u$ is the one containing $v$, which is $K(y_n)$.

## Depends on

- [Hyperbolicity at a zero on a logarithmic boundary fibre](boundary-logarithmic-hyperbolicity-cone.md)

## Proof depends on

- [Variation of the radius of strong hyperbolicity](strong-hyperbolicity-radius.md)
- [Local hyperbolicity and the initial form](initial-form-between-local-hyperbolicities.md)
- [Strong hyperbolicity along a segment into the initial cone](strong-hyperbolicity-along-a-segment.md)
- [The strong test passes throughout the selected cone](strong-test-throughout-the-selected-cone.md)
- [Geometry of a hyperbolicity cone](open-hyperbolicity-cone.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition (Cambridge University Press, 2024), Chapter 11 introduction, sequential convention, printed p. 357; §11.2.4, Lemma 11.27(ii) and proof sketch, printed pp. 370–372. [Author PDF](https://acsvproject.com/PemantleWilsonMelczer23.pdf)
- Y. Baryshnikov and R. Pemantle, ["Asymptotics of multivariate sequences, part III: quadratic points"](https://doi.org/10.1016/j.aim.2011.08.004), *Advances in Mathematics* 228 (2011), 3127–3206; numbering of arXiv:0810.4898v3: §2.4, Corollary 2.15(i) with its proof, which the lemma above quotes.
