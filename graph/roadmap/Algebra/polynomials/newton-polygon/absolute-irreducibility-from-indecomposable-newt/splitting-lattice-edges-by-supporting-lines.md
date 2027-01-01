# Splitting lattice edges by supporting lines

Let $Q,R$ be nonempty lattice polytopes in the plane and let $P=Q+R$.
For a nonzero vector $u$ and $C\in\{P,Q,R\}$ let $F_C(u)$ be the set of
maximizers of $u\cdot x$ on $C$. Write $v_C(u)=0$ for a point face. For a
segment face let $v_C(u)$ be its endpoint difference oriented so that a
counterclockwise quarter turn of $v_C(u)$ is a positive multiple of $u$.

Then

$$
v_P(u)=v_Q(u)+v_R(u).
$$

If $v_P(u)=0$, both contributions vanish. If $v_P(u)=ne$ with $n$ a positive
integer and $e$ a lattice vector with relatively prime coordinates, then
$v_Q(u)=ke$ and $v_R(u)=(n-k)e$ for a unique integer $0\le k\le n$.
A face may be the whole of a segment summand; reversing its perpendicular
normal reverses that segment's vector.

## Depends on

- [Integral Minkowski decompositions](integral-decomposition.md)
- [Exposed subsets as complete sets of maximisers](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/exposed-subsets/exposed-subsets-as-complete-sets-of-maximisers.md)
- [Primitive directions and the edge sequence of a lattice polygon](oriented-lattice-edges.md)

## Proof depends on

- [Maximizers of a continuous linear functional on a Minkowski sum](../../../../Geometry/convex-geometry/exposed-and-extreme-faces/to-exposed-add.md)
- [Extreme points of a convex hull lie in the generating set](../../../../Analysis/convex-analysis-and-variations/convex-sets-hulls-and-combinations/convex-hulls-of-finite-sets/extreme-points-of-convex-hull-lie-in-generating-set.md)
- [An integer linear combination equal to the greatest common divisor](../../../../NumberTheory/primes-primality/divisibility-factorization/divisor-sets-gcds-and-least-common-multiples/b-zout-coefficients-computed-by-the-euclidean-al/an-integer-linear-combination-equal-to-the-great.md)

## Expansion

Orient the supporting lines alike before adding their endpoint differences.
Use an integer linear combination of the coordinates of $e$ to recover $k$.

## Sources

Derived from addition of maximizing faces and the integer Bézout identity.
