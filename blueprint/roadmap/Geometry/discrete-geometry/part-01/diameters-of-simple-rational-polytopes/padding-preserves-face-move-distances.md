# Padding to prescribed dimension and excess without shortening face-move distances

Let $P$ be a nonempty compact polytope given by finitely many rational linear half-space inequalities, including rational right-hand sides. Assume its presentation is **regular**: at each point of $P$, every assignment of real values to the active rows (the inequalities tight there) is attained by applying their linear forms to a common direction. Equivalently, the active linear forms are linearly independent. Write $p=\dim P$ for its affine dimension and $f$ for its number of facets.

Take natural numbers $d,e,m$ with $p+3\leq d$, $f+2\leq e$, and $m\geq 1$. For any vertices $u,v$ of $P$, there is a nonempty compact rational polytope $\widetilde P$ with a regular presentation, dimension $d$, exactly $d+e$ facets, and vertices $\widetilde u,\widetilde v$ such that

$$
 d_m^P(u,v)\leq d_m^{\widetilde P}(\widetilde u,\widetilde v).
$$

Here $d_m^P$ is distance in the graph of extreme points of $P$ in which an edge joins distinct vertices in a common face of dimension at most $m$. Regularity implies simplicity and connectivity for all $m\geq1$ in this model.

## Depends on

- [Face-move graph](face-move-graph.md).
- [Simplex algorithm and the polytope model](../../../convex-geometry/linear-programming/simplex-algorithm.md), for the finite rational half-space description. The active-row condition is on that presentation, not an assumption about the combinatorial graph alone.
- Bridge the finite rational half-space and finite convex-hull models for both the initial and the padded polytope. Use their vertices, face dimensions and permitted vertex moves in either description.

## Proof depends on

- [Facets and vertex graphs of polytope products](facets-and-vertex-graphs-of-polytope-products.md), for facet-count additivity. The proof additionally uses additivity of affine dimension, regularity of the product presentation, and that a pair of vertices is a vertex of the product.
- Regular rational realizations of a simplex of dimension $d-p-2$ and a polygon with $e+p-f+1$ sides. The slack hypotheses give positive simplex dimension and at least three polygon sides. Their product with $P$ has dimension $d$ and facet count $f+(d-p-1)+(e+p-f+1)=d+e$.
- The same move allowance is used on the product and on $P$. The first-coordinate projection takes a product walk to a walk in $P$ after removing stationary steps; hence the length does not increase under projection. For the lifted endpoints, use one common vertex of the padding factors. The cited product projection theorem proves this for face moves, not just ordinary edges.

## Remarks

**Checked 2026-12-09.** The padding lemma is used in the fixed proof of [`OAI.Geometry.Hirsch.theorem_1_2`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Main.lean#L110-L118), through [`excess_of_cap`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Excess.lean#L76-L86). The solution module was replayed with `leanchecker --fresh`.

## Sources

- OpenAI Math, [`OAI.Geometry.Hirsch.pad_excess`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Excess.lean#L9-L28).
- [Active-row regularity](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Regular.lean#L20-L22), [regularity implies simplicity](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Regular.lean#L127-L139), [connectivity](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Polytope.lean#L39-L41), [regular products, dimensions and facets](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Product.lean#L63-L110), and [`Polytope.product_dist`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Product.lean#L119-L145), at the same revision.
- The regular rational [polygon](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Padding.lean#L151-L161) and [simplex](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Padding.lean#L243-L253) constructions at that revision.
