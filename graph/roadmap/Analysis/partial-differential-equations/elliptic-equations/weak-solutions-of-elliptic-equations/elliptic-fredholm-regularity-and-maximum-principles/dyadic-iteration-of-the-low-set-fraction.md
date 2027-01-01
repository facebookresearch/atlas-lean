# Dyadic iteration of the low-set fraction

Let $n\ge 1$ be an integer and $0 < \theta\le\Lambda$. Let $B_r$ be the open ball of radius $r$ centered at the origin in $\mathbb R^n$. There exist $0 < \delta < 1$, $\varepsilon>0$ and $C>0$ depending only on $n,\theta,\Lambda$ such that the following estimate holds.

Let $a=(a^{ij})$ be a real symmetric matrix of measurable functions on $B_8$ with

$$
|a^{ij}(x)|\le\Lambda,\qquad
\sum_{i,j=1}^n a^{ij}(x)\xi_i\xi_j\ge\theta|\xi|^2
\quad(x\in B_8,\ \xi\in\mathbb R^n).
$$

Let $u\ge 0$ be continuous on $\overline{B_8}$ and belong to $W^{2,n}(B_8)$. Suppose its weak derivatives satisfy

$$
\sum_{i,j=1}^n a^{ij}\partial_{ij}u\le\delta(1+u+|Du|)
\quad\text{almost everywhere in }B_8.
$$

If $u(x_*)\le 1$ for some $x_*\in\overline{B_1}$, the Lebesgue measures of its superlevel sets satisfy

$$
\bigl|\{x\in B_1:u(x)>t\}\bigr|\le C t^{-\varepsilon}
\qquad\text{for every }t>0.
$$

In particular, for a measurable vector field $b$ and scalar field $d$ on $B_8$ with $|b|\le\delta$ and $|d|\le\delta$, the differential inequality follows from

$$
Lu=-\sum_{i,j=1}^n a^{ij}\partial_{ij}u+b\cdot Du+d\,u\ge 0
\quad\text{almost everywhere in }B_8.
$$

Here $|b|$ is the Euclidean norm.

## Depends on

- [Nondivergence-form second-order uniformly elliptic operator](nondivergence-uniformly-elliptic-operator.md) for the principal matrix and sign convention.
- [Sobolev class $W^{k,p}(U)$](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md) and [Weak derivative of order $m$ on a set](../../../../function-spaces/sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md)
- [Lebesgue measure on $\mathbb R^n$](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-rn.md)

## Proof depends on

- [A uniform low-set fraction from a point on the dyadic parent](a-uniform-low-set-fraction-from-a-point-on-the-dyadic-parent.md)
- [Lebesgue differentiation theorem for doubling measures](../../../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-differentiation-theorem/ae-tendsto-average.md) applied to indicators on balls containing the shrinking dyadic cubes.
- [Haar measure of a dilate](../../../../../MeasureTheory/haar-measure/haar-measure-of-a-dilate.md) and [Lebesgue measure of a half-open box](../../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-of-a-half-open-box.md) for the volume ratio of balls and cubes.
- [Measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md) for countable additivity on disjoint parents.
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md) for the drift term.

## Related topics

- [Fivefold covering by disjoint open balls](../../../../../MeasureTheory/differentiation-of-measures/fivefold-covering-by-disjoint-open-balls.md) is a covering result for balls rather than dyadic cubes.

## Expansion

Use successive levels $M^j$ with the constants $M,c$ of the low-set estimate. Distinguish the maximal cubes of density strictly greater than $1-c$ from the inclusion-maximal members of the family of their parents. Sum on the latter family before passing from geometric levels to arbitrary positive thresholds.

## Sources

The power estimate and the dyadic argument are derived here. For context on the weak Harnack inequality: D. Gilbarg and N. S. Trudinger, [*Elliptic Partial Differential Equations of Second Order*](https://doi.org/10.1007/978-3-642-61798-0), Springer, 2001, §9.8, Theorem 9.22 (not read; unverified).
