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

## Well-definedness

Transitivity follows because the disagreement set of the first and third functions lies in the union of the two intervening disagreement sets; a finite union of capacity-zero sets has zero capacity. Any two quasicontinuous representatives of the Sobolev class agree almost everywhere on the whole space, hence quasieverywhere there by the two orders. Restricting to $E$ only shrinks their disagreement set.

## Proof depends on

- [Quasieverywhere order on an open set](quasieverywhere-order-on-an-open-set.md): apply to both orders before restricting the resulting equality to the set.

## Expansion

Attach Corollary 4.25 (p. 107) for existence of a quasicontinuous representative, and Theorem 4.4(3) (pp. 94–95) for closure of capacity-zero disagreement sets under finite union.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.3, Remark 4.28(3), p. 109](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=112); [Corollary 4.25, p. 107](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=110); [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95). [Theorem 4.4, pp. 94–95](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=97), for the capacity properties of the equivalence relation; Theorem 4.27, p. 108, for independence of the whole-space representative.

## Related topics

- [Sobolev trace theorem on bounded C¹ domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md): a different trace, with a boundary surface measure and a norm estimate.
