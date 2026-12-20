# Quasieverywhere with respect to Sobolev capacity

Fix $1<p<\infty$. A property holds **$p$-quasieverywhere** on $\mathbb R^n$ if it holds at every point outside a set $N\subseteq\mathbb R^n$ with $\operatorname{cap}_p(N)=0$.

Use the inhomogeneous Sobolev capacity: $\operatorname{cap}_p(A)$ is the infimum of $\int_{\mathbb R^n}(|w|^p+|\nabla w|^p)\,dx$ over $w\in W^{1,p}(\mathbb R^n)$ that are at least one Lebesgue-almost everywhere on some open neighborhood of $A$. The gradient has Euclidean length and an empty infimum is $+\infty$.

## Depends on

- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): the admissible functions are real first-order Sobolev functions on all of Euclidean space.
- [Weak derivative](../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md): the energy uses the vector of first weak derivatives.
- [Almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): the neighborhood condition on a test holds up to a Lebesgue-null set.
- [Complete lattice](../../../Order/lattices-boolean-algebras/complete-lattices-and-infinite-joins/complete-lattice.md): take the infimum of energies in the extended nonnegative reals.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §4.3, “Quasicontinuity”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=108), Department of Mathematics, Aalto University, 2026, Definition 4.21, printed p. 105. The capacity convention is [§4.1, Definition 4.1, p. 92](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=95).

## Related topics

- [Exceptional sets of a symmetric form](../../../Probability/markov-chains/dirichlet-forms/is-exceptional.md): exceptional sets for a symmetric Dirichlet form are defined by nests; no identification with this capacity is assumed.
- [Newtonian capacity](../capacity-and-asymmetry/capacity.md): the homogeneous Dirichlet-energy convention there differs from the full Sobolev energy here.
