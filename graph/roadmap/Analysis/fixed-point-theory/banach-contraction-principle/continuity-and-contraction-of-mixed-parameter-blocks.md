# Contracting blocks with independent parameters

Let $C$ be a nonempty closed subset of a Banach space, $\Lambda$ a subset of a Banach space and $K_\lambda:C\to C$ a family indexed by $\lambda\in\Lambda$.

Suppose the maps $K_\lambda:C\to C$ satisfy the summable mixed composition bound and depend continuously on $\lambda$ at each fixed state. For every fixed $m\ge1$ and $x\in C$, the map

$$(\lambda_1,\ldots,\lambda_m)\longmapsto K_{\lambda_m}\circ\cdots\circ K_{\lambda_1}(x)$$

is continuous on $\Lambda^m$. Moreover one can choose $m$ such that all these length-$m$ compositions are contractions with the same bound $\theta_m<1$.

## Depends on

- [Continuous map between topological spaces](../../../Topology/topological-spaces/continuous-map.md)
- [Summable mixed composition bound](summable-mixed-composition-bound.md)
- [Subspace topology](../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md): give $C$ and $\Lambda$ the topologies induced by the ambient norms.
- [Product topology](../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/product-topology.md): use the product topology on the independent parameters in $\Lambda^m$.
- [Contracting map](contracting-with.md): the single constant for all tuples of the chosen length must be less than one.

## Proof depends on

- [A map into a product space is continuous iff each coordinate function is continuous](../../../Topology/topological-spaces/subspace-quotient-and-dependent-product-topologi/continuous-into-product-iff-coordinates.md): project a parameter tuple onto its initial block and its last coordinate.
- [The composite of two continuous maps is continuous](../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-maps-composite-continuous.md): use the initial block projection with the induction hypothesis and the last projection with continuity at a fixed input.
- [A family of functions with a common Lipschitz constant is uniformly equicontinuous](../../../Topology/uniform-spaces/pointwise-and-uniform-convergence-of-equicontinuous-families/lipschitz-family-is-uniformly-equicontinuous.md): use the bound $\theta_1$ to control changes in the input uniformly in the last parameter. This does not require $\theta_1<1$.
- [Squeeze theorem for limits in an order topology](../../sequences-and-series/limits-of-real-sequences/squeeze.md): bound the output distance by the sum of the input and parameter errors in the induction step.
- [Terms of a convergent series tend to zero](../../sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum-tendsto-zero.md): apply to the series of bounds, indexed from one, to choose a length $m$ with $\theta_m<1$.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=280), AMS Graduate Studies in Mathematics 140, author’s preliminary version, §9.4, Theorem 9.12, (9.42) and the proof immediately after (9.43), printed p. 269 (PDF p. 280), for the mixed estimate, continuity induction and choice of a sufficiently long block.
- Mathlib, [`dist_triangle`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Pseudo/Defs.lean#L212-L213), [`LipschitzWith.dist_le_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Lipschitz.lean#L44-L49) and [`tendsto_iff_dist_tendsto_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Pseudo/Defs.lean#L1207-L1209) for the distance estimates and the limit criterion.
- Mathlib, [`Summable.tendsto_atTop_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/InfiniteSum/NatInt.lean#L298-L302) (the additive form of `Multipliable.tendsto_atTop_one`) for convergence of the bounds to zero.
