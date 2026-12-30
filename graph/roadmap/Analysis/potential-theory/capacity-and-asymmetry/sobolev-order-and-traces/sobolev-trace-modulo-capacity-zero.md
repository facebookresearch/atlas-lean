# Capacitary trace of a Sobolev class on an arbitrary set

Let $1<p<\infty$, $n\ge1$, $u\in W^{1,p}(\mathbb R^n)$, and let $E$ be **any** subset of $\mathbb R^n$. Choose a $p$-quasicontinuous representative $v$ of $u$: it equals $u$ Lebesgue-almost everywhere and, off open sets of arbitrarily small Sobolev $p$-capacity, is finite and continuous. The **capacitary trace** of $u$ on $E$ is the class of $v|_E$ under the following relation on functions $a,b:E\to[-\infty,+\infty]$:

$$
a\sim_E b\quad\Longleftrightarrow\quad
\operatorname{cap}_p\{x\in E:a(x)\ne b(x)\}=0.
$$

The capacity is taken in $\mathbb R^n$. There is no measurability requirement on $E$ and no measure on $E$ enters the definition. When $\operatorname{cap}_p(E)=0$, every two restrictions are equivalent; the trace then distinguishes no values.

For any $A\subseteq\mathbb R^n$, $\operatorname{cap}_p(A)$ is the infimum of $\int_{\mathbb R^n}(|w|^p+|\nabla w|^p)\,dx$ over $w\in W^{1,p}(\mathbb R^n)$ with $w\ge1$ Lebesgue-almost everywhere on some open neighborhood of $A$. Here $|\nabla w|$ is the Euclidean length of the weak gradient; the empty infimum is $+\infty$.

## Depends on

- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [Quotient set: the set of equivalence classes](../../../../SetTheory/sets-functions-relations/quotient-set.md): the trace is one class of restrictions, not a preferred pointwise function on $E$.
- [Weak derivative](../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md): the first weak partial derivatives of the real test function form the gradient in its energy.
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md): the energy and almost-everywhere admissibility of tests use ambient Lebesgue measure, even when the set tested is not measurable.
- [Inhomogeneous Sobolev capacity](../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-capacity/inhomogeneous-sobolev-capacity.md): the ambient capacity used in the relation on restrictions.
- [Sobolev quasicontinuity](../../quasicontinuity-of-sobolev-functions/sobolev-quasicontinuity.md): the condition on the representative before restriction.
- [Quasieverywhere with respect to Sobolev capacity](../../quasicontinuity-of-sobolev-functions/quasieverywhere-with-respect-to-sobolev-capacity.md): the exceptional sets allowed for agreement on $E$.

## Proof depends on

- [Existence of a quasicontinuous Sobolev representative](../../quasicontinuity-of-sobolev-functions/existence-of-a-quasicontinuous-sobolev-representative.md): supplies the whole-space representative to restrict.
- [Quasieverywhere uniqueness of quasicontinuous functions](../../quasicontinuity-of-sobolev-functions/quasieverywhere-uniqueness-of-quasicontinuous-functions.md): independence of the choice of representative on $\mathbb R^n$.
- [Sobolev capacity is an outer measure](../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-capacity/sobolev-capacity-is-an-outer-measure.md): the empty set, subsets and finite unions of capacity-zero sets in the equivalence relation and the restriction to $E$.

## Sources

[Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026 edition][kinnunen2026sobolev] (read 19 December 2026):

- [§4.3, Remark 4.28(3), p. 109](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=112): restriction to an arbitrary set and the role of positive capacity. The quotient above records agreement outside a set of capacity zero.
- [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95) and [Theorem 4.4(1)–(3), pp. 94–95](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=97): the capacity convention and its outer measure properties.
- [§4.3, Definition 4.21, p. 105](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=108): quasieverywhere agreement. [Definition 4.23, Remark 4.24 and Corollary 4.25, p. 107](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=110): quasicontinuity, open exceptional sets and existence of a representative. [Theorem 4.27, p. 108](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=111): uniqueness up to capacity zero.

[kinnunen2026sobolev]: https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf

## Related topics

- [Sobolev trace theorem on bounded C¹ domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md): a different trace, with a boundary surface measure and a norm estimate.
