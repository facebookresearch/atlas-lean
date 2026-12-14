# Randomized linear programming in two dimensions

Let $H$ be a set of $n$ closed half-planes in $\mathbb{R}^2$, let $F=\bigcap_{h\in H}h$ be their feasible region, and let $c\in\mathbb{R}^2$. Compare points by the lexicographic objective

$$K_c(p)=(c\cdot p,-p_x,-p_y),$$

with larger tuples preferred. Thus, among the maximizers of $c\cdot p$, the preferred point is the lexicographically smallest $(p_x,p_y)$. The program is *unbounded* when $F$ contains a ray $p+t d$ for $t\ge 0$ whose direction satisfies $K_c(d)>_{\mathrm{lex}}(0,0,0)$: either $c\cdot d>0$, or $c\cdot d=0$ and $d$ is lexicographically negative. This convention also covers $c=0$: the answer is the lexicographically smallest feasible point, unless such an improving ray exists.

For every $H$ and $c$, the two-dimensional randomized linear-programming algorithm correctly reports an improving ray when the program is unbounded, two or three certificate half-planes when it is infeasible, or the point maximizing $K_c$ otherwise, in $O(n)$ expected time and $O(n)$ worst-case storage; the expectation is over the algorithm's uniformly random permutation only.

In an $O(n)$ initialization phase, the algorithm tests for an improving direction. It either reports the corresponding ray, reports infeasibility, or returns certificate half-planes $h_1,h_2\in H$ such that the program constrained by $\{h_1,h_2\}$ has the same canonical tie-break and the unique optimum $v_2=\ell_1\cap\ell_2$, where $\ell_j$ bounds $h_j$. Let $h_3,\ldots,h_n$ be a uniformly random permutation of the remaining half-planes.

For $i=3,\ldots,n$, keep $v_i=v_{i-1}$ when $v_{i-1}\in h_i$. Otherwise, the new optimum lies on the boundary line of $h_i$ and is found by solving the one-dimensional program there against $h_1,\ldots,h_{i-1}$ with the restricted objective $K_c$; this takes $O(i)$ time. If that program is infeasible, its one or two certificates together with $h_i$ certify infeasibility of the two-dimensional program and the algorithm stops.

For every fixed feasible set $\{h_1,\ldots,h_i\}$, at most two of the random half-planes $h_3,\ldots,h_i$ have the property that removing them changes the canonical optimum. Since $h_i$ is uniform among these $i-2$ half-planes,

$$\Pr[\{h_1,\ldots,h_i\}\text{ is feasible and }v_i\ne v_{i-1}]\le\frac{2}{i-2}.$$

The single one-dimensional call that first detects infeasibility costs $O(n)$ and ends the algorithm. All other calls have expected total cost

$$\sum_{i=3}^n O(i)\frac{2}{i-2}=O(n).$$

No general-position assumption is required.

## Depends on

- [Closed half-plane](../low-dimensional-linear-programming/closed-half-plane.md)
- [Expected running time](../../randomized-algorithms/average-case-running-time/expected-time.md)

## Proof depends on

- [Average formula for the expected time over random orderings](../../randomized-algorithms/average-case-running-time/expected-time-uniform-permutation.md)
- [A violated constraint contains the new lexicographic optimum](../low-dimensional-linear-programming/a-violated-constraint-contains-the-new-lexicographic-optimum.md)
- [One-dimensional linear programming in linear time](../low-dimensional-linear-programming/one-dimensional-linear-programming-in-linear-time.md)
- [The two-dimensional lexicographic optimum changes with probability at most $2/m$](../low-dimensional-linear-programming/the-two-dimensional-lexicographic-optimum-changes-with-probability-at-most-two-over-m.md)

## Sources

- M. de Berg, O. Cheong, M. van Kreveld, and M. Overmars, *Computational Geometry: Algorithms and Applications*, 3rd ed., Springer, 2008: §4.3, Lemmas 4.5 and 4.6, pp. 73–75 (the boundary update and its one-dimensional solution); §4.4, Lemma 4.8, pp. 78–79 (backwards analysis and expected linear time); §4.5, pp. 79–82 (2DRandomizedLP, the initialization phase, certificates, unbounded programs, and linear storage).
- M. de Berg, O. Cheong, M. van Kreveld, and M. Overmars, [companion pseudocode collection](https://ics-websites.science.uu.nl/geobook/pseudo.pdf) for *Computational Geometry: Algorithms and Applications*, 3rd ed.: “2D Randomized LP,” p. 16 (outputs, certificate half-planes, random permutation, boundary update, and infeasibility certificates).
- R. Seidel, [“Small-Dimensional Linear Programming and Convex Hulls Made Easy”](https://link.springer.com/content/pdf/10.1007/BF02574699.pdf), *Discrete & Computational Geometry* 6 (1991), 423–434: pp. 425–426 and Theorem 1 (canonical lexicographic optima, removal of the general-position assumption, and expected $O(d!m)$ time); Appendix, pp. 432–433 (the lexicographic comparison and infeasible, bounded, and unbounded outputs).
