# Real-isometric plane complements with different holomorphic extension properties

In $\mathbb C^2$ with its usual complex coordinates consider

$$U_1=\mathbb C^2\setminus\mathbb R^2,\qquad U_2=\{(z_1,z_2)\in\mathbb C^2:z_2\ne0\}.$$

Here $\mathbb R^2$ consists of the points with both coordinates real. As subsets of Euclidean $\mathbb R^4$, these domains are carried to one another by a real-linear orthogonal map. But $U_2$ is a domain of holomorphy and $U_1$ is not. Thus real-linear isometries need not preserve the domain-of-holomorphy property.

A domain is a nonempty connected open set. Here a domain $U$ fails to be a domain of holomorphy if there are fixed nonempty open sets $V,W\subseteq\mathbb C^2$, with $W$ connected, $W\not\subseteq U$ and $V\subseteq U\cap W$, such that every holomorphic $f:U\to\mathbb C$ agrees on $V$ with some holomorphic $F:W\to\mathbb C$. The sets are independent of $f$; the function $F$ may depend on it.

## Depends on

- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphic means Fréchet differentiable over the complex scalars at each point of the open set.
- [Linear map](../../../../Algebra/modules/linear-map.md): the map carrying one domain onto the other is an invertible real-linear map preserving the Euclidean norm; complex linearity is not assumed.

## Proof depends on

- [Exists linear Isometry Equiv of inner eq](../../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/exists-linear-isometry-equiv-of-inner-eq.md): each omitted subspace is spanned by two real coordinate vectors, and a permutation of the real orthonormal basis interchanges the two planes.
- [Identity theorem for holomorphic maps](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): for $U_2$, an extension $F$ of $1/z_2$ on the required overlap would satisfy $z_2F=1$ throughout the connected $W$, which is impossible where $W$ meets $z_2=0$.
- [Parameter derivative of a fixed-interval integral](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md): in the coordinates $(z,w)=(z_1,z_2-i z_1^2)$ use the Cauchy integral in $z$ on $|\zeta|=1$, for $|z|<1$ and $|w|<1/2$. The contour avoids the transformed real plane. After parametrizing the circle, the derivative in the parameters is the integral of complex-linear maps, so the resulting function is holomorphic on this fixed bidisc.
- [Claim 3 in the proof of Cauchy's integral formula: $h \equiv 0$, so the formula holds](../../cauchy-theory/the-general-cauchy-theorem-and-integral-formula/curve-integral-dslope-eq-zero-and-cauchy.md): for $\operatorname{Im}w>0$ the disc and its boundary avoid the transformed plane. Cauchy's formula identifies the integral with the original function on this nonempty open part of the bidisc, which is enough for the common extension condition.

## Related topics

- [Hartogs extension theorem](../hartogs-extension-theorem/hartogs-extension.md): the removed real plane is not compact, so the compact-hole theorem does not give this example directly.
- [Hartogs extension across a subspace of codimension two](../hartogs-extension-theorem/exists-differentiable-on-eq-on-diff-codi.md): this theorem removes a subspace of complex codimension two, not the real plane in $U_1$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=52), v4.5 (December 9, 2026), §2.1, Example 2.1.6, printed p. 52, for both domain classifications and the real orthogonal equivalence; [Definition 2.1.1, p. 47](https://www.jirka.org/scv/scv.pdf#page=47), for the common extension condition. The example refers to the extension problem posed as an exercise in [Exercise 2.1.10, p. 51](https://www.jirka.org/scv/scv.pdf#page=51); its stronger global extension conclusion is not part of this statement. The fixed-circle construction in the description independently verifies just the common local continuation needed here, following the exercise’s coordinate-change hint and the Cauchy-integral method of Theorem 2.1.4, pp. 49–50. It is not a worked solution printed in Example 2.1.6.
