# Incidence bounds for straight unit-speed motions

Let a finite family of planar sites move in general position. Site $i$ has position $p_i(t)=a_i+t v_i$ at real time $t$, where $a_i$ is its initial position and $v_i$ is a fixed vector of Euclidean length one. Any four distinct sites are cocircular at most three times during the motion, and any three distinct sites are collinear at most twice. The first bound counts all cocircularities of the four sites, not just those on an empty circle.

## Proof sketch

Rubin uses the in-circle determinant. Write $p_i(t)=(x_i(t),y_i(t))$. Its squared norm has quadratic coefficient $\|v_i\|^2=1$ for every site. Subtracting $t^2$ times the row of ones from the row of squared norms leaves a determinant of degree at most three in $t$. For three sites, the collinearity determinant has a row of ones and two rows of affine coordinates, so has degree at most two. General position excludes persistent incidences; the root bound for these polynomials gives the two counts.

## Depends on

- [General position for moving planar sites](general-position-for-moving-planar-sites.md)
- [Cocircular points](../../delaunay-triangulations/cocircular.md)

## Proof depends on

- [The in-circle test as a lifted orientation test](../../delaunay-triangulations/the-in-circle-test-as-a-lifted-orientation-test.md)
- [Direction of three points](../../orientation-and-segment-intersection-tests/direction.md)
- [A polynomial over an integral domain has at most as many roots as its degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)

## Sources

- Natan Rubin, [*On Kinetic Delaunay Triangulations: A Near-Quadratic Bound for Unit Speed Motions*](https://doi.org/10.1145/2746228), *Journal of the ACM* 62(3), article 25 (2015). [Author manuscript, Appendix A, Lemma A.1 and its determinant proof; Appendix B for general position](https://arxiv.org/pdf/1312.2194v1).
