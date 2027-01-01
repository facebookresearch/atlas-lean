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

- [Exact Newton remainder of $1/(t-z)$ at m complex nodes](newton-remainder-of-the-cauchy-kernel.md), integrated against $\mu$, for $F=P+\omega_mH$ off $[a,b]$.
- [For a finite measure on a compact real interval and a bounded measurable weight, the integrals of the weight against $(t-z)^{-k}$ are holomorphic off the interval](holomorphy-of-cauchy-type-integrals-of-a-finite-measure-on-an-interval.md), with the weight $1$ and with the weight equal to $1/\omega_m$ on $[a,b]$ and $0$ elsewhere (a bounded Borel function, as the nodes lie off $[a,b]$), for holomorphy of $F$ and $H$ off $[a,b]$.
- [Hermite interpolation at complex nodes with repetitions: exactly one polynomial of degree less than m matches a function holomorphic near the nodes](hermite-interpolation-at-repeated-complex-nodes.md), to identify $P$ as the Hermite interpolant: $F-P=\omega_mH$ vanishes to order at least $k_c$ at each node $c$.
- [Product rule for holomorphic functions](../../../calculus-in-normed-spaces/frechet-derivatives/product-rule-holomorphic.md), for the derivatives of $\omega_mH$ at the nodes.
- [Newton form and symmetry of Hermite interpolation at complex nodes with repetitions](newton-form-of-hermite-interpolation-at-repeated-complex-nodes.md), for the divided differences as the Newton coefficients and their symmetry.
- [Monotonicity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral-mono.md), for the two bounds.
- [Integral of a nonnegative integrable function](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md) and [A nonnegative function with integral zero vanishes almost everywhere](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md), for the equality cases.
- [Point mass on a measurable set](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md), for the extremal measures $M\delta_a$ and $M\delta_b$.

## Related topics

- [Error of Hermite interpolation](../../../numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/hermite-interpolation-error.md): gives a mean-value remainder for real first-derivative data at distinct nodes; it does not give the exact remainder $\omega_mH$ for a Cauchy transform or its extremal measures.

## Expansion

- Settle the four lemma pages linked first under `## Proof depends on`; they are own results whose derivations are given with the change that adds them.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=124), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.2, (3.62) and Theorem 3.9, printed p. 112, for the Borel transform convention $F(z)=\int(t-z)^{-1}\,d\mu(t)$ of a finite Borel measure.

- C. de Boor, *Divided differences*, Surveys in Approximation Theory **1** (2005), 46–69 (arXiv:math/0502036): Proposition 7, p. 48, for Newton form and symmetry; Definition 37 and (39), p. 59, for confluent differences and their values on a reciprocal linear factor; (49)–(51), pp. 62–63, for the scalar identity and exact remainder.

The main result here is the integrated Cauchy-transform formula, its sharp endpoint bounds and both equality cases. The main result is derived here.
