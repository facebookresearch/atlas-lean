# Divided differences and sharp Hermite remainder bounds for a Cauchy transform

Let $\mu$ be a positive finite measure of mass $M>0$ supported on a real interval $[a,b]$, $a<b$, and set $F(z)=\int(t-z)^{-1}\,d\mu(t)$ for complex $z\notin[a,b]$ (the Cauchy transform of $\mu$, also called its Borel transform). Take $m\ge1$ nodes $z_1,\dots,z_m$ outside that interval, allowing repetitions, and write $\omega_j(z)=\prod_{i=1}^j(z-z_i)$, with $\omega_0=1$. The unique polynomial $P$ of degree less than $m$ interpolating $F$ at these nodes in the Hermite sense is

$$
 P(z)=\sum_{j=1}^m\omega_{j-1}(z)\int\frac{d\mu(t)}{\omega_j(t)}.
$$

A node occurring $k$ times prescribes the value and the derivatives through order $k-1$. For $1\le j\le m$, the confluent divided difference of $F$ at $z_1,\dots,z_j$ is the coefficient of $z^{j-1}$ in the Hermite interpolant of $F$ at those $j$ nodes. It equals the coefficient $\int d\mu/\omega_j$ of $\omega_{j-1}$ in the formula for $P$, and it is symmetric in $z_1,\dots,z_j$. The quotient $(F-P)/\omega_m$ extends holomorphically across the nodes, with value everywhere off $[a,b]$ given by

$$
 H(z)=\int\frac{d\mu(t)}{(t-z)\omega_m(t)}.
$$

If all nodes are real and less than $a$, then for every real $x<a$, including the nodes themselves,

$$
 \frac{M}{(b-x)\omega_m(b)}\ \le\ H(x)\ \le\ \frac{M}{(a-x)\omega_m(a)}.
$$

The lower bound is attained exactly by $M\delta_b$ and the upper bound exactly by $M\delta_a$. Thus the bounds are sharp for fixed mass, support interval, evaluation point and node list, without presuming the sign of $\omega_m(x)$.

## Depends on

- [Measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md): $\mu$ is a positive finite Borel measure on $\mathbb R$ with $\mu(\mathbb R\setminus[a,b])=0$ and $\mu(\mathbb R)=M$.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): the integrals against $\mu$ are of bounded continuous complex-valued functions on $[a,b]$.
- [Divided differences](../../../numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/divided-differences.md): defined there for distinct real nodes $x_0,\dots,x_j$ as the coefficient of $x^j$ in the interpolant at those nodes; the statement uses the same definition for complex, possibly repeated nodes, with Hermite interpolation.
- [Newton form of the interpolating polynomial](../../../numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/newton-form-of-the-interpolating-polynomial.md): the formula for $P$ is in this form, with the products $\omega_0,\dots,\omega_{m-1}$.
- [The divided difference is symmetric](dslope-comm.md): the case of two nodes.

## Proof depends on

- [Joint continuity of the divided difference](continuous-on-uncurry-dslope.md)
- [Norm of an integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)

## Related topics

- [Error of Hermite interpolation](../../../numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/hermite-interpolation-error.md): gives a mean-value remainder for real first-derivative data at distinct nodes; it does not give the exact remainder $\omega_mH$ for a Cauchy transform or its extremal measures.

## Expansion

A good expansion links:

- Existence and uniqueness of the Hermite interpolant of degree less than $m$ at complex, possibly repeated nodes, for a function holomorphic near the nodes (no page yet); [Hermite interpolant in Lagrange form](../../../numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/eval-hermite-interpolant.md) covers first-derivative data at distinct nodes.
- Confluent divided differences at complex, possibly repeated nodes, and their symmetry in the nodes (no page yet), extending [Divided differences](../../../numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/divided-differences.md) and [The divided difference is symmetric](dslope-comm.md).
- Holomorphy off $[a,b]$ of the Cauchy transform of a finite measure on $[a,b]$, and of $z\mapsto\int g\,d\mu/(t-z)$ for bounded continuous $g$ (no page yet); [Cauchy-type integral of a continuous density](../winding-numbers-of-closed-piecewise-c1-paths/cauchy-type-integral-of-a-continuous-density.md) is the contour version.
- The exact Newton-form remainder of $1/(t-z)$ at the nodes, $\frac{1}{t-z}=\sum_{j=1}^m\frac{\omega_{j-1}(z)}{\omega_j(t)}+\frac{\omega_m(z)}{(t-z)\omega_m(t)}$ (no page yet), with [Newton form of the interpolating polynomial](../../../numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/newton-form-of-the-interpolating-polynomial.md).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=124), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.2, (3.62) and Theorem 3.9, printed p. 112, for the Borel transform convention $F(z)=\int(t-z)^{-1}\,d\mu(t)$ of a finite Borel measure.

- C. de Boor, *Divided differences*, Surveys in Approximation Theory **1** (2005), 46–69 (arXiv:math/0502036): Proposition 7, p. 48, for Newton form and symmetry; Definition 37 and (39), p. 59, for confluent differences and their values on a reciprocal linear factor; (49)–(51), pp. 62–63, for the scalar identity and exact remainder.

The main result here is the integrated Cauchy-transform formula, its sharp endpoint bounds and both equality cases. The main result is derived here.
