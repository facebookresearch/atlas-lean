# Randomized linear programming in two dimensions

Let $H$ be a set of $n$ closed half-planes in $\mathbb{R}^2$. Suppose a nonzero objective has been rotated to the upward vertical direction $c=(0,1)$; all coordinates below are these rotated coordinates. Let $F=\bigcap_{h\in H}h$ and compare points by

$$
K(p)=(p_y,-p_x,-p_y),
$$

with larger tuples preferred. Thus the primary objective is to maximize $p_y$, and among its maximizers the preferred point is the lexicographically smallest $(p_x,p_y)$ in the rotated coordinates. There are two distinct ray outputs:

- an **objective-increasing ray** $p+t d\subseteq F$ for $t\ge 0$ with $d_y>0$, along which $p_y\to+\infty$;
- an **optimal ray** $p+t(-1,0)\subseteq F$ for $t\ge 0$ whose points all maximize $p_y$, showing that those maximizers have no lexicographically smallest point.

In this normalized setting, `2DRandomizedLP` correctly reports an objective-increasing ray when the primary objective is unbounded above, an optimal ray when the primary objective has a finite maximum but no lexicographically smallest maximizer, two or three certificate half-planes from $H$ whose intersection is empty when the program is infeasible, or the point maximizing $K$ otherwise. Its running time is $O(n)$ in randomized expectation, over its uniformly random permutation only, and its worst-case storage is $O(n)$.

In an $O(n)$ initialization phase, the algorithm first solves the one-dimensional feasibility problem for directions $d$ with $d_y>0$ that remain in every half-plane's recession cone. If such a direction exists, a second one-dimensional test on the half-planes tight in that direction either constructs an objective-increasing ray for the full input $H$ or reports infeasibility certified by half-planes from $H$. If no such direction exists, the direction test either returns two half-planes certifying that the primary objective is bounded, or returns the exceptional single half-plane whose inward normal is $(0,-1)$. In the exceptional case, the source scans for a second certificate; if none exists, a one-dimensional feasibility test either constructs an optimal ray for the full input $H$ or reports infeasibility certified by half-planes from $H$. In every remaining case the algorithm obtains $h_1,h_2\in H$ such that $\{h_1,h_2\}$ has a unique $K$-maximizer $v_2=\ell_1\cap\ell_2$, where $\ell_j$ bounds $h_j$. Let $h_3,\ldots,h_n$ be a uniformly random permutation of the remaining half-planes.

For $i=3,\ldots,n$, keep $v_i=v_{i-1}$ when $v_{i-1}\in h_i$. Otherwise, the new $K$-maximizer lies on the boundary line of $h_i$ and is found by solving the one-dimensional program there against $h_1,\ldots,h_{i-1}$ with the restricted normalized lexicographic order; this takes $O(i)$ time. If that program is infeasible, its one or two certificate half-planes from $H$ together with $h_i$ give two or three members of the full input $H$ whose intersection is empty, and the algorithm stops.

For every fixed feasible set $\{h_1,\ldots,h_i\}$, at most two of the random half-planes $h_3,\ldots,h_i$ have the property that removing them changes the canonical optimum. Since $h_i$ is uniform among these $i-2$ half-planes,

$$
\Pr[\{h_1,\ldots,h_i\}\text{ is feasible and }v_i\ne v_{i-1}]\le\frac{2}{i-2}.
$$

The single one-dimensional call that first detects infeasibility costs $O(n)$ and ends the algorithm. All other calls have expected total cost

$$
\sum_{i=3}^n O(i)\frac{2}{i-2}=O(n).
$$

No general-position assumption is required.

## Remarks

This page is a specialization, in coordinates rotated so that the nonzero objective is $(0,1)$, of de Berg et al.'s original output contract (Algorithm `2DRandomizedLP`, pp. 81–82):

> “If $(H,\vec c)$ is unbounded, a ray is reported. If it is infeasible, then two or three certificate half-planes are reported. Otherwise, the lexicographically smallest point $p$ that maximizes $f_{\vec c}(p)$ is reported.”

The specialization separates the source's two ray outputs: the scalar-objective unbounded ray from Lemma 4.9, and the ray of feasible optimal points returned when the scalar optimum is finite but has no lexicographically smallest maximizer.

## Depends on

- [Closed half-plane](../low-dimensional-linear-programming/closed-half-plane.md)
- [Expected running time](../../randomized-algorithms/average-case-running-time/expected-time.md)

## Proof depends on

- [Average formula for the expected time over random orderings](../../randomized-algorithms/average-case-running-time/expected-time-uniform-permutation.md)
- [A violated constraint contains the new lexicographic optimum](a-violated-constraint-contains-the-new-lexicographic-optimum.md)
- [One-dimensional linear programming in linear time](one-dimensional-linear-programming-in-linear-time.md)
- [The two-dimensional lexicographic optimum changes with probability at most $2/m$](the-two-dimensional-lexicographic-optimum-changes-with-probability-at-most-two-over-m.md)

## Sources

- M. de Berg, O. Cheong, M. van Kreveld, and M. Overmars, *Computational Geometry: Algorithms and Applications*, 3rd ed., Springer, 2008: §4.3, Lemmas 4.5 and 4.6, pp. 73–75 (the boundary update, one-dimensional solution, and its one- or two-half-plane infeasibility witnesses); §4.4, Lemma 4.8 and its proof, pp. 78–79 (backwards analysis, including degeneracy, and expected linear time); §4.5, p. 79 and Lemma 4.9 with proof, p. 80 (scalar-objective unboundedness and the feasible ray); pp. 80–81 (the two one-dimensional initialization tests, boundedness certificates, and the separate optimal-ray branch after rotating the nonzero objective to $(0,1)$); Algorithm `2DRandomizedLP` and Theorem 4.10, pp. 81–82 (the full-input outputs, two- or three-half-plane infeasibility certificates, $O(n)$ randomized expected time, and worst-case linear storage).
- M. de Berg, O. Cheong, M. van Kreveld, and M. Overmars, [companion pseudocode collection](https://ics-websites.science.uu.nl/geobook/pseudo.pdf) for *Computational Geometry: Algorithms and Applications*, 3rd ed.: “2D Randomized LP,” p. 16 (the original output contract, certificate half-planes, random permutation, boundary update, and later-infeasibility certificates).
- R. Seidel, [“Small-Dimensional Linear Programming and Convex Hulls Made Easy”](https://link.springer.com/content/pdf/10.1007/BF02574699.pdf), *Discrete & Computational Geometry* 6 (1991), 423–434: pp. 425–426 and Theorem 1 (canonical optima, removal of the general-position assumption, and expected $O(d!m)$ time); Appendix, pp. 432–433 (the lexicographic comparison and infeasible, bounded, and unbounded outputs).
