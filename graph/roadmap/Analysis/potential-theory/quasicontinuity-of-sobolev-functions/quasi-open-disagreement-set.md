# The disagreement set of quasicontinuous functions is quasi-open

Let $n$ be a natural number, $1<p<\infty$, and let $\operatorname{cap}_p$ denote the inhomogeneous Sobolev capacity on $\mathbb R^n$. Suppose that $u,v:\mathbb R^n\to[-\infty,+\infty]$ are $p$-quasicontinuous: each is finite and continuous as a real-valued function on the complement of an open set of arbitrarily small $p$-capacity, with the subspace topology on that complement.

The disagreement set

$$
D=\{x\in\mathbb R^n:u(x)\ne v(x)\}
$$

is $p$-quasi-open: for every $\varepsilon>0$ there is an open $G\subseteq\mathbb R^n$ with $\operatorname{cap}_p(G)<\varepsilon$ such that $D\cup G$ is open in $\mathbb R^n$.

## Depends on

- [Inhomogeneous Sobolev capacity](../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-capacity/inhomogeneous-sobolev-capacity.md)
- [Sobolev quasicontinuity](sobolev-quasicontinuity.md)
- [Topological space](../../../Topology/topological-spaces/topological-space.md)

## Proof depends on

- [Sobolev capacity is an outer measure](../../function-spaces/sobolev-spaces-and-variational-foundations/sobolev-capacity/sobolev-capacity-is-an-outer-measure.md)
- [Countable subadditivity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md)
- [The set where two continuous maps into a Hausdorff space agree is closed](../../../Topology/general-topology/hausdorff-separation/hausdorff-agreement-set-closed.md)
- [Subspace topology](../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)

## Expansion

Separate the capacity bound for a common exceptional set from the topological condition for quasi-openness. Include infinite values of either function.

## Sources

- The quasi-openness assertion is derived here. For the capacity and quasicontinuity conventions only: [Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026, §4.1, Definition 4.1, p. 92; Remark 4.5, p. 95; §4.3, Definition 4.23 and Remark 4.24, p. 107)][kinnunen2026sobolev] (not read; unverified).

[kinnunen2026sobolev]: https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=110
