# The additive Cousin problem on an open subset of the plane

Let $\Omega\subseteq\mathbb C$ be open, and let $(U_i)_{i\in I}$ be a family of open sets with union $\Omega$, with any index set $I$. For all $i,j\in I$ let $g_{ij}:U_i\cap U_j\to\mathbb C$ be a [holomorphic function](../cauchy-riemann-equations/holomorphic-function.md), and suppose that

$$
g_{ij}(z)+g_{jk}(z)=g_{ik}(z)\qquad\text{for all }i,j,k\in I\text{ and }z\in U_i\cap U_j\cap U_k.
$$

Then there are holomorphic functions $h_i:U_i\to\mathbb C$, one for each $i\in I$, with

$$
h_i(z)-h_j(z)=g_{ij}(z)\qquad\text{for all }i,j\in I\text{ and }z\in U_i\cap U_j.
$$

In particular, for two open sets $U,V\subseteq\mathbb C$, every holomorphic function on $U\cap V$ is the difference of a holomorphic function on $U$ and a holomorphic function on $V$. Neither $\Omega$ nor the sets $U_i$ need to be connected.

## Depends on

- [Holomorphic function](../cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [Existence of smooth partitions of unity](../../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/partition-of-unity-existence.md), for the open cover $(U_i)$ of the manifold $\Omega$
- [Compact exhaustion with every complementary component meeting the original complement](../meromorphic-functions-on-the-riemann-sphere/runge-exhaustions/exhaustion-preserving-complement-components.md), only for the fact that $\Omega$ is a countable union of compact sets, which the partition of unity requires
- [The global barred equation on a plane domain](../../several-complex-variables/wirtinger-derivatives-and-the-cauchy-green-trans/the-global-barred-equation-on-an-arbitrary-plane-domain.md), on each connected component of $\Omega$
- The connected components of an open subset of the plane are open (`IsOpen.connectedComponentIn` in Mathlib).
- Holomorphic functions on an open set are analytic, and so smooth in the real variables (`DifferentiableOn.analyticOnNhd` in Mathlib).
- [Vanishing of the Wirtinger derivative at points of complex differentiability](../../several-complex-variables/hartogs-extension-theorem/bar-deriv-eq-zero-of-differentiable-at.md)
- [Leibniz rule for Wirtinger derivatives](../../several-complex-variables/wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along-fun-mul.md), along $1$, where the derivative is [$\partial/\partial\bar z$](../../several-complex-variables/wirtinger-derivatives-and-the-cauchy-green-trans/bar-deriv-along-one.md)
- [Cauchy–Riemann criterion for complex differentiability](../../several-complex-variables/hartogs-extension-theorem/differentiable-at-of-bar-deriv-eq-zero.md)

## Expansion

Compare the statement and its sign convention with the section of Hörmander's book cited below.

## Related topics

- [Neighborhood independence of hyperfunctions](../../../distributions/sato-hyperfunctions-and-frequency-splitting/hyperfunction-neighborhood-independence.md): the case of two open sets.
- [Mittag-Leffler's theorem](../../entire-functions/mittag-leffler-theorem/README.md): prescribed principal parts, where the given functions are differences of meromorphic functions.

## Sources

- Lars Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed., North-Holland Mathematical Library 7, North-Holland, 1990, §1.4, for the equation $\partial u/\partial\bar z=f$ and the additive Cousin problem on open subsets of $\mathbb C$. The proof from the linked results is derived here.
