# Large face-move distances at prescribed dimension and facet excess

Use nonempty compact polytopes given by finitely many linear half-space inequalities in a finite-dimensional real vector space, with rational coefficients and right-hand sides in some basis. The dimension is the affine dimension. A face is a convex extreme subset; a facet is a nonempty face of codimension one. The vertices are the extreme points. A polytope is simple if each vertex belongs to exactly as many facets as the dimension. For a nonnegative integer $m$, join two distinct vertices if they lie in a common face of dimension at most $m$. Write $d_m$ for graph distance, measured by the number of edges in a shortest walk. The case $m=1$ is the ordinary vertex graph.

For every pair of real numbers $a,b>0$, there are real numbers $c,\delta>0$ and a natural number $N$ such that the following holds for **every** pair of natural numbers $d,e$ with $\min(d,e)\geq N$. There is a simple rational polytope $P$ of dimension $d$ with exactly $d+e$ facets and connected ordinary vertex graph, with vertices $u,v$ satisfying

$$
 d_{\lfloor\min(d,e)^\delta\rfloor}(u,v) \geq c e \min(e^a,d^b).
$$

The same $P$ has the prescribed dimension, facet count, and distance bound. No relation between the rates of growth of $d$ and $e$ is imposed. Once $a,b$ are fixed, $c,\delta,N$ are independent of both $d$ and $e$. Take $N$ at least one, so that the displayed move allowance is positive and the graph contains the connected ordinary vertex graph.

## Depends on

- [Simplex algorithm and the polytope model](../../../convex-geometry/linear-programming/simplex-algorithm.md), for the finite inequality description.
- Bridge the finite rational half-space and finite convex-hull models: a nonempty bounded polytope given by inequalities is the convex hull of its finitely many vertices. Identify the faces, their dimensions and the permitted vertex moves in these two descriptions.
- [Face-move graph](face-move-graph.md), including its vertex, face, and dimension conventions.

## Proof depends on

- [Capped constructions with bounded dimension and facet count](capped-face-move-constructions.md), with a scale chosen from a geometric progression and a separate multiplicity parameter. The proof uses the normalized objective gap of one at the two extreme vertices.
- [Padding to prescribed dimension and excess without shortening face-move distances](padding-preserves-face-move-distances.md), to adjust the two counts at the chosen move allowance.
- [Comparing face-move and ordinary graph distances](face-move-distance-comparison.md), for connectivity and the inclusion of the ordinary graph. The needed monotonicity for two positive allowances is the same walk argument, or `Polytope.dist_anti` in the source.
- The geometric-scale selection and budget estimates in the cited proof: for $s=\min(d,e)$, choose a scale between $s^{1/4}$ and $s^{1/3}$, and choose the multiplicity from $e$ and the square of that scale. This leaves room for the padding even when $d$ and $e$ are very different.

## Remarks

In his Section 1, Santos defines $H(n,d)$ to be the maximum ordinary graph diameter of a $d$-polytope with $n$ facets (Lemma 1.1). He writes: “The best upper bounds we have for $H(n, d)$ in general are a quasi-polynomial one by Kalai and Kleitman [25] and one linear in fixed dimension proved by Barnette and improved by Larman and then Barnette again [1, 3, 35]. These bounds take the following form (the second one assumes $d \ge 3$): $H(n, d) \le n^{\log_2(d)+1}, \quad H(n, d) \le \frac{2^{d-2}}{3} n.$” (§1, display set inline). He states the polynomial Hirsch conjecture as Conjecture 1.3: there is a single polynomial $f(n)$ bounding the diameter of every polytope with $n$ facets.

OpenAI (24 November 2026, §1) writes: ‘There is also a bound with both the dimension $d$ and the facet excess $E = n - d$ prescribed. This includes the classical $d$-step case $E = d$, as well as regimes in which the two parameters grow at very different rates.’ The source is an unrefereed preprint.

**Checked 2026-12-09.** The statement of this page is proved by [`OAI.Geometry.Hirsch.theorem_1_2`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Main.lean#L110-L118). Its type was compared with the [challenge statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Hirsch.lean#L153-L160) at the same revision, using the [challenge configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Hirsch.json) to identify the solution module. `leanchecker --fresh` replayed the solution module; the theorem uses only `Classical.choice`, `Quot.sound` and `propext`. The challenge statement is not the proof.

## Sources

- OpenAI Math, [`OAI.Geometry.Hirsch.theorem_1_2`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Main.lean#L110-L118), with the [polytope model](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Polytope.lean#L9-L47), [half-space system and its body](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Faces.lean#L30-L38), [face and facet conventions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Faces.lean#L13-L28), [vertices and the face-move graph](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Graph.lean#L16-L22), and [`excess_of_cap`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/Hirsch/Excess.lean#L30-L103) for the deduction from the capped constructions.
- F. Santos, “A counterexample to the Hirsch conjecture,” *Annals of Mathematics* (2) 176 (2012), 383–412, Section 1 (Lemma 1.1, the bounds of Kalai–Kleitman and of Barnette and Larman, Conjecture 1.3), <https://doi.org/10.4007/annals.2012.176.1.7>. The locators are those of [author manuscript arXiv:1006.2814v3](https://arxiv.org/abs/1006.2814v3).
- OpenAI, “Superpolynomial graph diameter of simple polytopes,” November 24, 2026, Section 1, Theorem 1.2, [unrefereed preprint](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Superpolynomial-graph-diameter-of-simple-polytopes-November-24-2026/paper.pdf).
