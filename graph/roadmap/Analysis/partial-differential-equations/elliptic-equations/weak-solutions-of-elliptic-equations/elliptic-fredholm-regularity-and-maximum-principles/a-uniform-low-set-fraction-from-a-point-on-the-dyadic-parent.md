# A uniform low-set fraction from a point on the dyadic parent

Let $n\ge 1$ be an integer and $0 < \theta\le\Lambda$. Write $B_r$ for the open ball of radius $r$ about $0$ in $\mathbb R^n$ and $|E|$ for Lebesgue measure. There are constants $0 < \delta < 1$, $M>1$ and $0 < c < 1$, depending only on $n,\theta,\Lambda$, with the following property.

Let $a=(a^{ij})$ be a real symmetric matrix of measurable functions on $B_8$ satisfying

$$
|a^{ij}(x)|\le\Lambda,\qquad
\sum_{i,j=1}^n a^{ij}(x)\xi_i\xi_j\ge\theta|\xi|^2
\quad(x\in B_8,\ \xi\in\mathbb R^n).
$$

Suppose $u\ge 0$ is continuous on $\overline{B_8}$, belongs to $W^{2,n}(B_8)$ and satisfies, with weak derivatives,

$$
\sum_{i,j=1}^n a^{ij}\partial_{ij}u\le\delta(1+u+|Du|)
\quad\text{almost everywhere in }B_8.
$$

Take as roots the cubes $s(k+[0,1)^n)$ meeting $B_1$, where $s=1/(4\sqrt n)$ and $k\in\mathbb Z^n$. Bisect each side repeatedly, keeping the half-open convention. Let $Q$ be any cube in these trees and $t\ge 1$.

- If $Q$ is a root, suppose $u(x_*)\le 1$ at some $x_*\in\overline{B_1}$.
- Otherwise suppose $u(x)\le t$ at some point of the immediate dyadic parent of $Q$.

In either case $u$ is at most $Mt$ on at least a fraction $c$ of $Q$:

$$
\bigl|\{x\in Q:u(x)\le Mt\}\bigr|\ge c|Q|.
$$

## Depends on

- [Nondivergence-form second-order uniformly elliptic operator](nondivergence-uniformly-elliptic-operator.md) for the principal matrix and sign convention.
- [Sobolev class $W^{k,p}(U)$](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md) and [Weak derivative of order $m$ on a set](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)
- [Lebesgue measure on $\mathbb R^n$](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-rn.md)

## Proof depends on

- [Local smooth approximation of Sobolev functions by mollification](../../../../function-spaces/sobolev-spaces-and-variational-foundations/friedrichs-mollifier-sobolev-approximation.md)
- [A continuous function attains its minimum on a nonempty compact set](../../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md) and [Fermat's theorem at a local minimum](../../../../real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-s-theorem-at-a-local-minimum.md) along lines through a contact point.
- [Spectral theorem for Hermitian matrices](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md) for the trace and determinant bounds on a real symmetric Hessian.
- [Area formula for locally Lipschitz maps](../../../../../MeasureTheory/geometric-measure-theory/euclidean-hausdorff-measure/area-formula-for-locally-lipschitz-maps.md) for the image of the contact set under the gradient map.
- [Haar measure of a dilate](../../../../../MeasureTheory/haar-measure/haar-measure-of-a-dilate.md), [Positive volume of Euclidean open balls](../../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/densities-of-euclidean-sets/positive-volume-of-euclidean-open-balls.md) and [Lebesgue measure of a half-open box](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-of-a-half-open-box.md)

## Expansion

Distinguish the fixed comparison ball for a root from the ball scaled to a descendant. For a smooth approximation, compare the volume of a ball of slopes with the volume of the contact set for a tilted radial barrier. Control the error in the differential inequality with the original measurable coefficients.

## Sources

The low-set fraction is derived here. For context on the weak Harnack inequality: D. Gilbarg and N. S. Trudinger, [*Elliptic Partial Differential Equations of Second Order*](https://doi.org/10.1007/978-3-642-61798-0), Springer, 2001, §9.8, Theorem 9.22 (not read; unverified).
