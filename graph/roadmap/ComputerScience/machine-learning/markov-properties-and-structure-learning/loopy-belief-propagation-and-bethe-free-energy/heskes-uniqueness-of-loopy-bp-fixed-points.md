# Heskes: convexity conditions for uniqueness of loopy belief propagation fixed points

Stable fixed points of loopy belief propagation are local minima of the Bethe free energy, and the fixed point is unique whenever the Bethe free energy is convex on the constraint set, as for graphs with at most one cycle.

**Theorem (Heskes).** Consider a pairwise model with nonempty finite state spaces and strictly positive potentials on a finite graph $G$ and its Bethe free energy $F_{\mathrm{Bethe}}$ on the local polytope. (1) Every asymptotically stable fixed point of parallel loopy belief propagation corresponds to a local minimum of $F_{\mathrm{Bethe}}$ under the local-polytope constraints. (2) If $F_{\mathrm{Bethe}}$ is convex on the local polytope, it has a unique stationary point and hence loopy belief propagation has a unique fixed point. (3) Convexity holds whenever the negative entropy terms admit an allocation: nonnegative weights $\alpha_{v,uv}$ on pairs of a node and an incident edge with $\sum_{v}\alpha_{v,uv}\le1$ for each edge and $\sum_{uv\ni v}\alpha_{v,uv}\ge d_v-1$ for each node $v$. Such an allocation exists for every graph with at most one cycle in each connected component; with interaction strengths taken into account, weaker allocation conditions still give uniqueness.

## Expansion

Part (1) compares the linearization of the message update at a fixed point with the Hessian of the Lagrangian dual. Parts (2)–(3) split $F_{\mathrm{Bethe}}$ into convex pieces using that edge entropy minus node entropy is concave on consistent pairs, so an allocation of node entropies to edges yields a convex sum. A good expansion adds pages for the Bethe dual, the entropy-allocation lemma and the single-cycle construction.

## Depends on

- [Belief propagation is exact on trees](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/sum-weight-mul-eq-belief.md)
- [Loopy belief propagation fixed points are stationary points of the Bethe free energy](bp-fixed-points-are-bethe-stationary-points.md)

## Proof depends on

- [Belief propagation is exact on trees](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/sum-weight-mul-eq-belief.md)
- [Loopy belief propagation fixed points are stationary points of the Bethe free energy](bp-fixed-points-are-bethe-stationary-points.md)

## Sources

- T. Heskes, *On the uniqueness of loopy belief propagation fixed points*, Neural Computation 16(11):2379-2413, 2004. Sections 3-5 (convexity of the Bethe free energy and uniqueness conditions). <https://doi.org/10.1162/0899766041941943>
