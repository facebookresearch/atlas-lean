# Euclidean minimum spanning trees in higher dimensions

**Open question as posed in TOPP 5.** Fix a positive integer dimension $d$. For a set of $n\ge 1$ points in $\mathbb{R}^d$, how close to $n\log n$ can the running time for constructing a Euclidean minimum spanning tree come? TOPP names no model of computation. Its Partial and Related Results add that, as of its 2002 revision, the best upper bounds approach quadratic time for large $d$.

## Depends on

- [Euclidean minimum spanning tree of a point set](euclidean-minimum-spanning-tree.md)

## Proof depends on

The question presupposes no answer.

## Related topics

- [Testing for a red and a blue point at distance at most one](bichromatic-unit-distance-test.md)
- [Expected time to find a bichromatic closest pair](bichromatic-closest-pair-time.md)
- [Expected time to construct a Euclidean minimum spanning tree](euclidean-spanning-tree-expected-time.md)
- [Euclidean minimum spanning tree in O(n log n) time](../../delaunay-triangulations/euclidean-minimum-spanning-tree-in-o-n-log-n-time.md): the planar case.

## Expansion

- Verify the $\Omega(n\log n)$ depth lower bound for element distinctness on $n$ real inputs against a source that specifies randomized algebraic decision trees with fixed-degree polynomial sign tests, a constant error bound below $1/2$ on each input, and a finite family of trees or a uniform height bound for each $n$.

## Sources

- E. D. Demaine, J. S. B. Mitchell and J. O’Rourke (eds.), [The Open Problems Project, problem 5](https://topp.openproblem.net/p5), Statement, Status/Conjectures and Partial and Related Results, [entry at revision e82a6ed](https://github.com/edemaine/topp/blob/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems/P.000005).
- D. Grigoriev, M. Karpinski, F. Meyer auf der Heide and R. Smolensky, [*A lower bound for randomized algebraic decision trees*](https://doi.org/10.1007/BF01270387), *Computational Complexity* 6 (1996), 357–375, abstract.
