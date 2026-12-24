# Logarithmic bound for the critical Sobolev capacity of a ball

Take $p=n$ with $n\ge2$. There is a constant $C=C(n)>0$ such that, for every $x\in\mathbb R^n$ and $0<r\le\tfrac12$, the open Euclidean ball $B(x,r)$ satisfies

$$
\operatorname{Cap}_n(B(x,r))\le C\bigl(\log(1/r)\bigr)^{1-n}.
$$

At this exponent $\operatorname{Cap}_n(\{x\})=0$ for every $x\in\mathbb R^n$.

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
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md): the infimum for the center is at most the infimum over the smaller class of tests for the ball.
- [Logarithmic cutoff for critical Sobolev capacity](logarithmic-cutoff-for-critical-sobolev-capacity.md)

## Expansion


Use the [logarithmic cutoff for critical Sobolev capacity](logarithmic-cutoff-for-critical-sobolev-capacity.md) from Remark 4.13. Verify that it lies in $W^{1,n}(\mathbb R^n)$ and is admissible for the open ball, then bound both the function term and the weak-gradient term in the full Sobolev energy.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), §4.2, [Remark 4.13 and the paragraph immediately following it, p. 100](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=103). The capacity is [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95).
