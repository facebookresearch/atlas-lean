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

- [A polynomial over an integral domain has at most as many roots as its degree](../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md)
- [Rank–nullity theorem](../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md)

## Expansion

A good expansion links:

- a page defining the closed support of a Borel measure on $\mathbb R$, with the fact that its complement is a null set;
- a page for the integral form $P_{jk}=b+\int\frac{d\mu(t)}{(t-z_j)(t-\overline{z_k})}$ of the Pick matrix of such an $F$;
- a page showing that the kernel of a positive semidefinite Hermitian matrix is the set where its quadratic form vanishes;
- a page for the dimension of the space of polynomials of degree at most $d$ vanishing on $m$ given points;
- [A polynomial over an integral domain has at most as many roots as its degree](../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md) and the [rank–nullity theorem](../../../LinearAlgebra/linear-maps-and-duality/rank-of-a-linear-map/rank-nullity-theorem/rank-nullity.md).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=133), AMS Graduate Studies in Mathematics 157 (2014), §3.4, Theorem 3.20, (3.94)–(3.96), printed pp. 121–122, for the setting: functions on the upper half-plane of the form $a+bz+\int(\frac1{t-z}-\frac{t}{1+t^2})\,d\mu(t)$ with $a$ real, $b\ge0$ and $\int(1+t^2)^{-1}d\mu<\infty$. The main result is derived here.
