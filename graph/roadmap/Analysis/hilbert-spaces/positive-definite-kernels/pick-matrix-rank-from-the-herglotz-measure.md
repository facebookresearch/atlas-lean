# Rank of a Pick matrix from the support of a Herglotz measure

Take a real $a$, a slope $b\ge0$ and a positive Borel measure $\mu$ on $\mathbb R$ with $\int (1+t^2)^{-1}d\mu(t)<\infty$. In the upper half-plane set

$$
F(z)=a+bz+\int_{\mathbb R}\left(\frac{1}{t-z}-\frac{t}{1+t^2}\right)d\mu(t).
$$

For any $N\ge1$ distinct upper-half-plane nodes $z_1,\ldots,z_N$, the Hermitian Pick matrix

$$
P_{jk}=\frac{F(z_j)-\overline{F(z_k)}}{z_j-\overline{z_k}}
$$

is positive semidefinite, that is, $c^*Pc\ge0$ for every $c\in\mathbb C^N$. The closed support of $\mu$ is the set of real points every open neighbourhood of which has positive $\mu$-measure. If $m$ is the number of points in the closed support of $\mu$ (put $m=\infty$ for infinite support), then

$$
\operatorname{rank}P=\min\{N,\,m+\mathbf 1_{\{b>0\}}\}.
$$

Thus a positive slope counts as one extra direction, regardless of its magnitude. Infinite support gives positive definiteness for every choice of distinct nodes. The zero measure with $b=0$ gives rank zero, including for real constant $F$.

## Depends on

- [Measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Lower Lebesgue integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Upper Half Plane](../../../AlgebraicGeometry/hodge-theory/limiting-hodge-structures/upper-half-plane.md)
- [Positive operator on a real or complex inner product space](../../operator-theory/bounded-operators/positive-operator-hilbert.md)

## Proof depends on

- [The Pick matrix of $a+bz+\int(\frac1{t-z}-\frac t{1+t^2})\,d\mu(t)$ is $b+\int\frac{d\mu(t)}{(t-z_j)(t-\overline{z_k})}$](integral-form-of-the-pick-matrix-of-a-herglotz-function.md): the quadratic form $c^*Pc=b|\sum_kc_k|^2+\int|\sum_kc_k/(t-\overline{z_k})|^2d\mu$.
- [A positive semidefinite form vanishes exactly on the kernel](../../../LinearAlgebra/positive-definite-matrices/positive-definite-and-semidefinite-matrices/dot-product-mul-vec-zero-iff.md): the kernel of $P$ is where $c^*Pc=0$.
- [Integral of a nonnegative integrable function](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md): to pass from $\int|p_c/q|^2d\mu=0$ to the extended nonnegative integral.
- [A nonnegative function with integral zero vanishes almost everywhere](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md): zero integral iff the nonnegative integrand vanishes almost everywhere.
- [Positive mass in every neighbourhood](../../../MeasureTheory/measures/regular-measures/support-membership-by-positive-mass-in-every-nei/positive-mass-in-every-neighbourhood.md): positive mass of every neighbourhood of a support point.
- [The support of a measure on a hereditarily Lindelöf space is conull](../../../MeasureTheory/measures/regular-measures/support-membership-by-positive-mass-in-every-nei/support-of-a-measure-is-conull.md): with $X=\mathbb R$, for the converse.
- [Polynomials of degree at most $d$ vanishing at $m$ distinct points form a space of dimension $\max(d+1-m,0)$](../../approximation-theory/polynomial-approximation-and-interpolation/lagrange-interpolation/polynomials-of-bounded-degree-vanishing-at-given-points.md): the kernel dimension $\max(N-\mathbf 1_{\{b>0\}}-m,0)$.
- [Lagrange interpolation over a field](../../../Algebra/polynomials/univariate-polynomial-arithmetic/lagrange-interpolation-over-a-field.md): the interpolation formula at distinct field-valued nodes.
- [Rank–nullity theorem](../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md): the rank of $P$ from its kernel.
- [Second-countable topological space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/second-countable-topological-space.md): the definition of second countability.
- The open intervals with rational endpoints form a countable base of the topology of $\mathbb R$ (plain text).

## Expansion

- Check the setting against Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.4, Theorem 3.20, (3.94)–(3.96), printed pp. 121–122.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=133), AMS Graduate Studies in Mathematics 157 (2014), §3.4, Theorem 3.20, (3.94)–(3.96), printed pp. 121–122, for the setting: functions on the upper half-plane of the form $a+bz+\int(\frac1{t-z}-\frac{t}{1+t^2})\,d\mu(t)$ with $a$ real, $b\ge0$ and $\int(1+t^2)^{-1}d\mu<\infty$. The main result is derived here.
