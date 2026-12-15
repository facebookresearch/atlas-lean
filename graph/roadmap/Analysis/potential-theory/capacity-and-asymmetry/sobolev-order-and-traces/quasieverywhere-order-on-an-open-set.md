# Quasieverywhere order on an open set

Let $1<p<\infty$, $n\ge1$, and let $O\subseteq\mathbb R^n$ be open. Suppose that $u,v:O\to[-\infty,+\infty]$ are $p$-quasicontinuous. If $u\le v$ Lebesgue-almost everywhere on $O$, then

$$
\operatorname{cap}_p\{x\in O:u(x)>v(x)\}=0.
$$

Thus the order holds $p$-quasieverywhere in $O$. In particular, if $u=v$ Lebesgue-almost everywhere in $O$, then they agree $p$-quasieverywhere in $O$ (apply the implication in both directions). Quasicontinuity on $O$ means that, outside an open exceptional set of arbitrarily small ambient Sobolev $p$-capacity, the restriction to the remainder of $O$ is finite and continuous in the subspace topology. Neither function is required to be a Sobolev function.

For any $A\subseteq\mathbb R^n$, $\operatorname{cap}_p(A)$ is the infimum of $\int_{\mathbb R^n}(|w|^p+|\nabla w|^p)\,dx$ over $w\in W^{1,p}(\mathbb R^n)$ with $w\ge1$ Lebesgue-almost everywhere on some open neighborhood of $A$. Here $|\nabla w|$ is the Euclidean length of the weak gradient; the empty infimum is $+\infty$.

## Depends on

- [Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Euclidean space $\mathbb{R}^n$](../../../function-spaces/sobolev-embedding-theorem/e.md)
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md)
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md)
- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md): write the positivity set on the common continuity set as the intersection with an ambient open set.
- [Weak derivative](../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md): the first weak partial derivatives of the real test function form the gradient in its energy.
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md): the energy and almost-everywhere admissibility of tests use ambient Lebesgue measure, even when the set tested is not measurable.

## Proof idea

Outside a common exceptional open set $G$ of arbitrarily small capacity, the restrictions of $u,v$ are real and continuous. The set where $u>v$ there is $U\setminus G$ for some open $U\subseteq O$ and has Lebesgue measure zero. Remark 4.26 applied to the open set $G\cup U$, deleting $U\setminus G$, gives $\operatorname{cap}_p(G\cup U)=\operatorname{cap}_p(G)$. The full violation set lies in $G\cup U$. No difference of two infinite values is formed.

## Proof depends on

- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md): on the common continuity set the pair is real-valued and continuous, and the strict comparison is open there.

## Expansion

Attach finite subadditivity of the ambient inhomogeneous Sobolev capacity (Theorem 4.4(3), pp. 94–95), together with Remark 4.26, p. 108, on removing a Lebesgue-null subset of an open set, for the common exceptional set and the union of the two order-exception sets in the equality case.

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§4.3, Remark 4.26, the proof of Theorem 4.27, and Remarks 4.28(1)–(2), p. 108](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=111); [Definition 4.23 and Remark 4.24, p. 107](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=110); [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95). Remark 4.28(1) gives local equality and (2) obtains order via the positive part; using the strict violation set on the common finite-valued complement avoids undefined subtraction. See [Definition 4.21, p. 105](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=108) for quasieverywhere and [Theorem 4.4, pp. 94–95](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=97) for the capacity properties.
