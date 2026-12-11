# Capacitary trace of a Sobolev class on an arbitrary set

Let $1<p<\infty$, $n\ge1$, $u\in W^{1,p}(\mathbb R^n)$, and let $E$ be **any** subset of $\mathbb R^n$. Choose a $p$-quasicontinuous representative $v$ of $u$: it equals $u$ Lebesgue-almost everywhere and, off open sets of arbitrarily small Sobolev $p$-capacity, is finite and continuous. The **capacitary trace** of $u$ on $E$ is the class of $v|_E$ under the equivalence relation

$$
a\sim_E b\quad\Longleftrightarrow\quad
\operatorname{cap}_p\{x\in E:a(x)\ne b(x)\}=0.
$$

The capacity is taken in $\mathbb R^n$. There is no measurability requirement on $E$ and no measure on $E$ enters the definition. When $\operatorname{cap}_p(E)=0$, every two restrictions are equivalent; the trace then distinguishes no values.

For any $A\subseteq\mathbb R^n$, $\operatorname{cap}_p(A)$ is the infimum of $\int_{\mathbb R^n}(|w|^p+|\nabla w|^p)\,dx$ over $w\in W^{1,p}(\mathbb R^n)$ with $w\ge1$ Lebesgue-almost everywhere on some open neighborhood of $A$. Here $|\nabla w|$ is the Euclidean length of the weak gradient; the empty infimum is $+\infty$.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)

## Well-definedness

The choice of representative does not affect the class. Two choices agree almost everywhere on $\mathbb R^n$. Apply quasieverywhere order in both directions there. Their disagreement set has zero capacity, as does its intersection with $E$. This uses the almost-everywhere equality of the **whole-space representatives**, not a test for Lebesgue-almost-everywhere equality on $E$.

## Proof depends on

- [Quasieverywhere order on an open set](quasieverywhere-order-on-an-open-set.md): apply to both orders before restricting the resulting equality to the set.

## Expansion

Supply existence of a quasicontinuous representative for each whole-space Sobolev class (Corollary 4.25), and finite subadditivity of capacity for the union of capacity-zero exceptional sets (Theorem 4.4).

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.3, Remark 4.28(3), p. 109](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=112); [Corollary 4.25, p. 107](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=110); [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95).

## Related topics

- [Sobolev trace theorem on bounded C¹ domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-trace-theorem.md): a different trace, with a boundary surface measure and a norm estimate.
