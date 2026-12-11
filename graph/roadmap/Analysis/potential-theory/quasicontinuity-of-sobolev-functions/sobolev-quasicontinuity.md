# Sobolev quasicontinuity

Fix $1<p<\infty$. A function $u:\mathbb R^n\to[-\infty,+\infty]$ is **$p$-quasicontinuous** if for every $\varepsilon>0$ there is an open set $G\subseteq\mathbb R^n$ with $\operatorname{cap}_p(G)<\varepsilon$ such that $u$ is finite on $\mathbb R^n\setminus G$ and its restriction there is continuous as a real-valued function in the subspace topology.

Use the inhomogeneous Sobolev capacity: $\operatorname{cap}_p(A)$ is the infimum of $\int_{\mathbb R^n}(|w|^p+|\nabla w|^p)\,dx$ over $w\in W^{1,p}(\mathbb R^n)$ that are at least one Lebesgue-almost everywhere on some open neighborhood of $A$. The gradient has Euclidean length and an empty infimum is $+\infty$.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): the admissible functions are real first-order Sobolev functions on all of Euclidean space.
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): the neighborhood condition on a test holds up to a Lebesgue-null set.
- [Subspace topology](../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md): use the relative topology on the complement of the small open set.
- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md): on that complement the restriction is continuous into the real line.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §4.3, “Quasicontinuity”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=110), Department of Mathematics, Aalto University, 2026, Definition 4.23 and Remark 4.24, printed p. 107; the open-exceptional-set convention uses outer regularity, §4.1, Remark 4.5, pp. 95–96. The capacity convention is [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95).

## Related topics

- [Quasi-continuous functions](../../../Probability/markov-chains/dirichlet-forms/is-quasi-continuous.md): that notion is defined by a nest for a symmetric form on $L^2$, rather than small sets for this $p$-capacity.
