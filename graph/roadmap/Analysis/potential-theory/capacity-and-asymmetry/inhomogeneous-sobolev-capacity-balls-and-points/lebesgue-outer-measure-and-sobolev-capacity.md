# Lebesgue outer measure is bounded by Sobolev capacity

Fix $1<p<\infty$. For every subset $E$ of $\mathbb R^n$, its Lebesgue outer measure $m^*(E)$ satisfies

$$
m^*(E)\le \operatorname{Cap}_p(E).
$$

For $E\subseteq\mathbb R^n$, use the full Sobolev energy:

$$
\operatorname{Cap}_p(E)=\inf_u\int_{\mathbb R^n}\bigl(|u(y)|^p+|\nabla u(y)|^p\bigr)\,dy.
$$

The infimum runs over real $u\in W^{1,p}(\mathbb R^n)$ for which some open $U\supseteq E$ satisfies $u\ge1$ Lebesgue-almost everywhere on $U$. Here $|\nabla u|$ is the Euclidean norm of the weak gradient; if there is no admissible $u$, the infimum is $+\infty$.

## Depends on

- [Complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md): capacity is defined by an infimum in the extended nonnegative reals.
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Weak derivative](../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md)
- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)

## Proof depends on

- [Monotonicity of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md): comparison with the volume of an open set containing $E$.
- [Integral of a constant on a set](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): the integral of the indicator of the open set is its volume.
- [Monotonicity of the integral almost everywhere](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono-ae.md): comparison of that indicator with the energy density of an admissible function.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), §4.2, [Lemma 4.9, p. 98](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=101). The capacity is [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95).
