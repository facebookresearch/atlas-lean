# Randomized linear programming in two dimensions

Let $H$ be a set of $n$ closed half-planes in $\mathbb{R}^2$ and let $c\in\mathbb{R}^2$ be an objective vector. The algorithm first reports a ray when the program is unbounded, or reports infeasibility when appropriate. Otherwise, choose certificate half-planes $h_1,h_2\in H$ proving that the program is bounded and has a unique lexicographically smallest optimum, let $v_2$ be the intersection of their boundary lines, and let $h_3,\ldots,h_n$ be a uniformly random permutation of the remaining half-planes.

For $i=3,\ldots,n$, keep $v_i=v_{i-1}$ when $v_{i-1}\in h_i$. Otherwise, the new optimum lies on the boundary line of $h_i$ and is found by solving the one-dimensional program there against $h_1,\ldots,h_{i-1}$; this takes $O(i)$ time, and failure of that one-dimensional program supplies certificates of infeasibility. The returned point is the lexicographically smallest maximizer.

For every fixed set of the first $i$ half-planes, removing a uniformly random last half-plane changes the optimum for at most two choices. Hence the probability of an $O(i)$ update is at most $2/i$. The algorithm therefore uses $O(n)$ expected time and worst-case $O(n)$ storage. No general-position assumption is required.

## Depends on

- [Linear program](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/linear-program.md)
- [Expected running time](../../randomized-algorithms/average-case-running-time/expected-time.md)

## Proof depends on

- [Average formula for the expected time over random orderings](../../randomized-algorithms/average-case-running-time/expected-time-uniform-permutation.md)

## Sources

- M. de Berg, O. Cheong, M. van Kreveld, and M. Overmars, [*Computational Geometry: Algorithms and Applications*, pseudocode](https://ics-websites.science.uu.nl/geobook/pseudo.pdf), 3rd ed., Springer, 2008: “2D Randomized LP,” p. 15 (certificate half-planes, random permutation, boundary update, and outputs).
- M. de Berg, O. Cheong, M. van Kreveld, and M. Overmars, [*Computational Geometry: Algorithms and Applications*](https://ics-websites.science.uu.nl/geobook/), 3rd ed., Springer, 2008: Lemma 4.5, pp. 73–74 (a violating constraint puts the new optimum on its boundary); Lemma 4.6, p. 75 (the one-dimensional update costs $O(i)$); Lemma 4.8 and its proof, pp. 78–79 (the $2/i$ backwards bound, $O(n)$ expected time, and linear storage); §4.5, pp. 79–82 (removing artificial bounds and handling unbounded programs).
- R. Seidel, [“Small-Dimensional Linear Programming and Convex Hulls Made Easy”](https://link.springer.com/content/pdf/10.1007/BF02574699.pdf), *Discrete & Computational Geometry* 6 (1991), 423–434: Theorem 1, pp. 425–426 (expected $O(d!m)$ time and canonical lexicographic optimum, with the general-position assumption explicitly dropped); Appendix, pp. 432–434 (infeasible, bounded, and unbounded outputs).
