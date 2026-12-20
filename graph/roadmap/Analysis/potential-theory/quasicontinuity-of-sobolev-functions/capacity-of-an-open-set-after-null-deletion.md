# Capacity of an open set after null deletion

Let $1<p<\infty$. For every open $G\subseteq\mathbb R^n$ and every Lebesgue-null set $E\subseteq\mathbb R^n$,

$$
\operatorname{cap}_p(G\setminus E)=\operatorname{cap}_p(G).
$$

The deleted set is only assumed to have zero Lebesgue measure, not zero capacity. Openness is required of $G$; the claim is not invariance under arbitrary changes on Lebesgue-null sets.

Use the inhomogeneous Sobolev capacity: $\operatorname{cap}_p(A)$ is the infimum of $\int_{\mathbb R^n}(|w|^p+|\nabla w|^p)\,dx$ over $w\in W^{1,p}(\mathbb R^n)$ that are at least one Lebesgue-almost everywhere on some open neighborhood of $A$. The gradient has Euclidean length and an empty infimum is $+\infty$.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): the admissible functions are real first-order Sobolev functions on all of Euclidean space.
- [Euclidean Volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md): nullity of the removed set refers to ordinary Euclidean Lebesgue measure.
- [Topological space](../../../Topology/topological-spaces/topological-space.md): $G$ and the admissible neighborhoods are open in the usual topology on $\mathbb R^n$.

## Proof depends on

- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): if $w$ is admissible for $G\setminus E$ on $O$, then $O\cup G$ is open and its part outside $O$ is contained in $E$. Thus $w\ge1$ almost everywhere on $O\cup G$ and is admissible for $G$.
- [Complete lattice](../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md): any test admissible for $G$ also tests $G\setminus E$. The two admissible classes therefore have identical infima of energies, including when they are empty.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §4.3, “Quasicontinuity”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=111), Department of Mathematics, Aalto University, 2026, Remark 4.26 and its admissible-neighborhood argument, printed p. 108. The capacity convention is [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95).
