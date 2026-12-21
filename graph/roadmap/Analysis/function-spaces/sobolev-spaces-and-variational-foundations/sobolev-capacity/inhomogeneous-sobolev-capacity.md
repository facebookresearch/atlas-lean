# Inhomogeneous Sobolev capacity

Fix $1<p<\infty$ and a set $E\subseteq\mathbb R^n$. A real function $u\in W^{1,p}(\mathbb R^n)$ is admissible for $E$ if there is an open set $O\supseteq E$ on which $u\ge 1$ Lebesgue-almost everywhere. Its energy is

$$
\mathcal E_p(u)=\int_{\mathbb R^n}\bigl(|u(x)|^p+|\nabla u(x)|^p\bigr)\,dx,
$$

where $\nabla u$ is the weak gradient. The inhomogeneous Sobolev $p$-capacity is

$$
\operatorname{cap}_p(E)=\inf\{\mathcal E_p(u): u\text{ is admissible for }E\}\in[0,\infty].
$$

If no admissible function exists, the infimum is $+\infty$. No measurability of $E$ is required.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../sobolev-embedding-theorem/mem-sobolev-wk.md): admissible functions and their first weak derivatives belong to $L^p$.
- [Weak derivative](../../sobolev-embedding-theorem/is-weak-deriv.md): the components of the weak gradient are weak first partial derivatives.
- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md): the energy integrates a nonnegative density against Lebesgue measure.
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): the exceptional set in the neighbourhood condition has Lebesgue measure zero.
- [Topological space](../../../../Topology/topological-spaces/topological-space.md): the neighbourhood is an open superset of the given set.
- [Complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md): energies have an infimum in $[0,\infty]$, with empty infimum equal to its greatest element.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §4.1, “Sobolev capacity”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95), Department of Mathematics, Aalto University, 2026, Definition 4.1, printed p. 92.

## Related topics

- [Newtonian capacity](../../../potential-theory/capacity-and-asymmetry/capacity.md): the Newtonian energy on that page uses only a gradient term and a different admissible class.
