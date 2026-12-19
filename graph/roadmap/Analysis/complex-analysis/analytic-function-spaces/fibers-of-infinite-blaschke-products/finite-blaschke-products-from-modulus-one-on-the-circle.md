# Finite Blaschke products from modulus one on the circle

Let $U\subseteq\mathbb C$ be a domain containing the closed unit disc. Suppose $f:U\to\mathbb C$ is holomorphic and $|f(z)|=1$ for every $|z|=1$. Its zeros in the open disc form a finite list $a_1,\ldots,a_m$ when repeated according to multiplicity. There exists $c\in\mathbb C$ with $|c|=1$ such that

$$f(z)=c\prod_{j=1}^m\frac{z-a_j}{1-\overline{a_j}z}\qquad(z\in U).$$

A zero at $0$ contributes a factor $z$. If the list is empty, $f$ is the constant $c$.

## Depends on

- [Open unit disc](../../geometric-function-theory/riemann-mapping-theorem/unit-disk.md)
- [Is Plane Domain](../../../not-yet-classified/hayman-problem694-source-formulation/is-plane-domain.md)
- [Multiplicity of a root of $f = w$](../../entire-functions/tur-n-s-three-value-problem/root-mult.md)
- [Blaschke factors](blaschke-factor.md)

## Proof depends on

- [A holomorphic function not identically zero has finitely many zeros in a disc](../../cauchy-theory/finite-zeros-in-ball-of-not-identically.md)
- [The divided differences of a holomorphic function are holomorphic](../../cauchy-theory/isolated-singularities/differentiable-on-iterate-dslope.md)
- [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../../cauchy-theory/maximum-modulus-principle.md)
- [Identity theorem for holomorphic maps](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md)

## Related topics

- [Nonconstant holomorphic functions of modulus one on the unit circle cover the unit disc](../../geometric-function-theory/ball-subset-image-of-norm-eq-one-on-sphe.md): under the same circle condition the image of a nonconstant function contains the unit disc; that statement does not identify the function.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=90), v1.10 (November 5, 2026), §3.5: Exercise 3.5.8, p. 90, for the setting (a function holomorphic on a domain containing the closed unit disc, of modulus one on the unit circle), and Proposition 3.5.2, p. 88, for the disc factor $(z-a)/(1-\overline{a}z)$. The main result is derived here.
