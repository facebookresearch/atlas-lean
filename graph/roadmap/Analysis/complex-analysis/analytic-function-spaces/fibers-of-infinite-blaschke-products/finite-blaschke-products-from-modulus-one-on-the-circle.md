# Finite Blaschke products from modulus one on the circle

Let $U\subseteq\mathbb C$ be a domain containing the closed unit disc. Suppose $f:U\to\mathbb C$ is holomorphic and $|f(z)|=1$ for every $|z|=1$. Its zeros in the open disc form a finite list $a_1,\ldots,a_m$ when repeated according to multiplicity. There exists $c\in\mathbb C$ with $|c|=1$ such that

$$f(z)=c\prod_{j=1}^m\frac{z-a_j}{1-\overline{a_j}z}\qquad(z\in U).$$

A zero at $0$ contributes a factor $z$. If the list is empty, $f$ is the constant $c$.

## Depends on

- [Open unit disc](../../geometric-function-theory/riemann-mapping-theorem/unit-disk.md): the zeros are counted in the open disc; the modulus condition is imposed on its whole boundary circle.
- [Is Plane Domain](../../../not-yet-classified/hayman-problem694-source-formulation/is-plane-domain.md): connectedness of the open set matters when carrying the identity beyond the disc.
- [Multiplicity of a root of $f = w$](../../entire-functions/tur-n-s-three-value-problem/root-mult.md): the list contains one entry for each order of vanishing, not just one for each point.
- [Blaschke factors](blaschke-factor.md): for $a\ne0$ the displayed factor differs from the normalized Blaschke factor by a constant of modulus one, absorbed into $c$. At zero use $z$, not the zero function obtained by totalizing $|a|/a$.

## Proof depends on

- [A holomorphic function not identically zero has finitely many zeros in a disc](../../cauchy-theory/finite-zeros-in-ball-of-not-identically.md): the boundary condition and continuity rule out $f$ vanishing identically on the open disc. Since the closed disc lies in $U$, there are finitely many interior zeros. Each has finite order.
- [The divided differences of a holomorphic function are holomorphic](../../cauchy-theory/isolated-singularities/differentiable-on-iterate-dslope.md): put $P(z)=\prod_j(z-a_j)$ and $Q(z)=\prod_j(1-\overline{a_j}z)$. Remove one zero at a time by division by $z-a_j$ and multiplication by $1-\overline{a_j}z$. The divided difference extends across $a_j$ and removes one order of vanishing there. The multiplier does not vanish on the closed disc. Thus $H=fQ/P$ extends holomorphically throughout $U$ and is zero-free on the closed disc. There $|H|=1$ on the circle because $|z-a|=|1-\bar a z|$ for $|z|=1$.
- [A holomorphic map into a strictly convex space is constant if its norm attains a maximum on a connected open set](../../cauchy-theory/maximum-modulus-principle.md): on the closed disc both $H$ and $1/H$ are continuous, and they are holomorphic inside. A maximum of either modulus above one would be attained inside, forcing constancy and contradicting the boundary values of its modulus. Thus $|H|=1$ inside, and the same principle forces $H$ to be a constant $c$ there.
- [Identity theorem for holomorphic maps](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): the holomorphic identity $fQ=cP$ extends from the disc to the connected set $U$. The zeros of $P$ are in the open disc; every zero of $Q$ is outside the closed disc. Hence $Q$ cannot vanish in $U$, and division there gives the claimed formula.

## Related topics

- [Nonconstant holomorphic functions of modulus one on the unit circle cover the unit disc](../../geometric-function-theory/ball-subset-image-of-norm-eq-one-on-sphe.md): under the same circle condition the image of a nonconstant function contains the unit disc; that statement does not identify the function.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=90), v1.10 (November 5, 2026), §3.5. The factorization is posed as an exercise in Exercise 3.5.8(a)–(d), p. 90. The outline removes the interior zeros and treats the zero-free case separately. For the disc factor and its boundary modulus see Proposition 3.5.2, p. 88.
