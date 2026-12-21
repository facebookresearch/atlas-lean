# Power bound for the Sobolev capacity of a ball

Fix $1<p<\infty$. There is a constant $C=C(n,p)>0$ such that for every $x\in\mathbb R^n$ and $0<r\le1$, the open Euclidean ball $B(x,r)$ satisfies

$$
\operatorname{Cap}_p(B(x,r))\le C r^{n-p}.
$$

Every bounded subset of $\mathbb R^n$ has finite $p$-capacity. When $1<p<n$, each $x\in\mathbb R^n$ satisfies $\operatorname{Cap}_p(\{x\})=0$.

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

## Proof depends on

- [Monotonicity of the integral almost everywhere](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-mono-ae.md): bounds both terms of the energy by integrals over the ball of twice the radius.
- [Complete lattice](../../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md): for a subset of a ball the class of tests is larger, so its energy infimum is no greater than the ball’s.

## Expansion

Supply the weak-gradient and energy estimates for the radial, piecewise linear cutoff in Lemma 4.11, including the finite-energy estimate at large radii used in Remark 4.12(1) (p. 99).

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), §4.2, [Lemma 4.11 and Remarks 4.12(1)–(2), p. 99](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=102). The capacity is [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95).
