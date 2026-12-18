# How fast can a Euclidean minimum spanning tree be found?

**Open question as posed in TOPP 5.** Fix a positive integer dimension $d$. For a set of $n\ge 1$ points in $\mathbb{R}^d$, how close to $n\log n$ can the running time for constructing a Euclidean minimum spanning tree come? TOPP names no model of computation; the $\Omega(n\log n)$ bound it cites is a lower bound on the depth of randomized algebraic decision trees for element distinctness. Its Partial and Related Results add that, as of its 2002 revision, the best upper bounds approach quadratic time for large $d$.

## Depends on

- [Euclidean minimum spanning tree of a point set](euclidean-minimum-spanning-tree.md)

## Proof depends on

The question presupposes no answer.

## Related topics

- [Randomized decision tree depth for element distinctness](randomized-depth-for-element-distinctness.md): the $\Omega(n\log n)$ benchmark cited by TOPP concerns polynomial sign tests for element distinctness, not a running-time theorem for tree construction on a real RAM.
- [Expected time to construct a Euclidean minimum spanning tree](euclidean-spanning-tree-expected-time.md)
- [Euclidean minimum spanning tree in O(n log n) time](../../delaunay-triangulations/euclidean-minimum-spanning-tree-in-o-n-log-n-time.md): the planar case.

## Sources

- E. D. Demaine, J. S. B. Mitchell and J. O’Rourke (eds.), [The Open Problems Project, problem 5](https://topp.openproblem.net/p5), Statement, Status/Conjectures and Partial and Related Results, [entry at revision e82a6ed](https://github.com/edemaine/topp/blob/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems/P.000005).
