# Capped constructions with bounded dimension and facet count

Given a natural number $k\geq2$ and a real $0<\eta<1$, there are a natural base $B\geq2$, a real $\gamma>0$, and a natural threshold $h_0$ with the following property. For every natural number $h\geq h_0$ and every natural number $r\geq1$, put $L=B^h$. There is a nonempty compact rational polytope $P$ with a regular finite half-space presentation and a real linear objective $\ell$ of positive range on $P$. A presentation is regular if the normal linear forms of the inequalities tight at each point are linearly independent. The dimension and the number of facets satisfy

$$
 \dim P\leq L^\eta,\qquad f(P)\leq r L^{1+\eta}.
$$

There are vertices attaining the minimum and the maximum of $\ell$. For vertices $u,v$ put $g(u,v)=|\ell(u)-\ell(v)|/(\max_P\ell-\min_P\ell)$ and $m=\lfloor L^\gamma\rfloor$. Distance $d_m$ counts edges in the graph in which two distinct vertices are adjacent if they lie in a common face of dimension at most $m$. For every pair $u,v$ of vertices of this same $P$:

- If $g(u,v)=1$, then $d_m(u,v)\geq rL^k$.
- In all cases, $d_m(u,v)\geq rL^{k-1}\max\{0,Lg(u,v)-8\}$.

The thresholds and the exponent of the move allowance are chosen before $h,r$. This construction bounds the size of $P$ from above; it does not prescribe exact dimension or facet count.

## Depends on

- [Simplex algorithm and the polytope model](../../../convex-geometry/linear-programming/simplex-algorithm.md), for the finite rational inequality description and linear objectives. The coefficients and right-hand sides are rational in a chosen basis; the objective itself is real.
- Bridge the finite rational half-space and finite convex-hull models: pass from the bounded intersection of finitely many half-spaces to the convex hull of its vertices, with the same faces and face-move distances.
- [Face-move graph](face-move-graph.md), with vertex distances measured in the graph for the stated allowance.

## Proof depends on

- The simultaneous full-crossing and prescribed local-crossing bounds provided by `OAI.Geometry.Hirsch.finiteScale`, with the degree parameter increased by one in `cap_of_crossing`.
- The transfer of those bounds to the finite rational inequality system in `cappedSeed_of_grid`: cap the system to obtain a bounded body, then make the system regular and rational without losing the distance estimates for separated pairs.

## Expansion

Separate the crossing bounds on one finite grid from the construction of bounded systems and the rational stabilization step. The latter has to retain the dimension and facet-count bounds as well as the distance estimates; preserving only the two extreme vertices would not prove the second distance bound above. The finite-grid bound is itself a high-level ingredient; its expansion can separate the numerical layer bounds from the scheduler that supplies the crossing construction.

**Checked 2026-12-09.** The capped construction is used in the fixed solution of [`OAI.Geometry.Hirsch.theorem_1_2`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Main.lean#L110-L118), whose module was replayed with `leanchecker --fresh`.

## Sources

- OpenAI Math, [`OAI.Geometry.Hirsch.capped`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Main.lean#L21-L33), [`CappedSeed` and `CapLemma`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Statements.lean#L45-L59), [active-row regularity](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Regular.lean#L20-L22), [vertices and the face-move graph](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Graph.lean#L16-L22), and [objective and normalized gap](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Polytope.lean#L66-L79).
- OpenAI Math, [`cappedSeed_of_grid` and `cap_of_crossing`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Crossing.lean#L94-L160) and [regularization and rationalization with distance control](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Stability.lean#L114-L140).
