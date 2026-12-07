# Euclidean minimum spanning trees in higher dimensions

**Question as posed (TOPP 5).** Fix the dimension $d$. For $n$ points in $\mathbb{R}^d$, a Euclidean minimum spanning tree is a spanning tree on the $n$ points, with no other vertices, whose total Euclidean edge length is as small as possible. Can it be computed in time close to the $\Omega(n\log n)$ lower bound? TOPP cites the randomized algebraic decision-tree lower bound as its benchmark; Grigoriev, Karpinski, Meyer auf der Heide and Smolensky prove the $\Omega(n\log n)$ bound for element distinctness in that model. How does the time required to construct a Euclidean minimum spanning tree depend on the fixed dimension?

Related Atlas material: [Euclidean minimum spanning tree in O(n log n) time](../../../proximity-and-geometric-algorithms/delaunay-triangulations/euclidean-minimum-spanning-tree-in-o-n-log-n-time.md).

## Depends on

- [Minimum spanning tree of a vertex list](../../../../algorithm-design-and-optimization/approximation-algorithms/double-tree-approximation-for-metric-tsp/is-min-spanning.md)
- [Algebraic decision tree](../../convex-hull-algorithms/part-01/algebraic-decision-tree.md)

## Proof depends on

The question does not assume an answer.

## Expansion

Keep the dimension and the cost model explicit.

## Sources

- [The Open Problems Project, problem 5](https://topp.openproblem.net/p5).
- [A lower bound for randomized algebraic decision trees](https://doi.org/10.1007/BF01270387).
