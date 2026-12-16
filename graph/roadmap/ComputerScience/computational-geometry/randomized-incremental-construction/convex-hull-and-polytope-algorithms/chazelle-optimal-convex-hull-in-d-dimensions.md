# Chazelle's optimal deterministic convex hull algorithm

Derandomizing randomized incremental construction yields a deterministic algorithm that computes the convex hull of n points in any fixed dimension d in worst-case time n log n plus n to the floor of d/2, which is worst-case optimal.

**Theorem (Chazelle, 1993).** Let $d \ge 2$ be fixed. Running times are in the real RAM model (exact arithmetic on real numbers at unit cost). There is a deterministic algorithm that, given $n \ge d + 1$ points in $\mathbb{R}^d$ in general position (no $d + 1$ on a common hyperplane), computes the facial structure (all faces and their incidences) of their convex hull in worst-case time $O(n \log n + n^{\lfloor d/2 \rfloor})$; dually, it computes the face lattice of the intersection of $n$ halfspaces whose bounding hyperplanes are in general position and whose common intersection contains a given interior point, in the same time.

The bound is worst-case optimal: for $d \ge 4$ the hull of $n$ points can have $\Theta(n^{\lfloor d/2 \rfloor})$ faces (cyclic polytopes), and for $d = 2$ sorting reduces to computing the hull, so $\Omega(n \log n)$ operations are needed by algebraic computation trees. Before this paper deterministic optimal algorithms were known in even dimension and for $d \le 3$; the randomized algorithm of Clarkson and Shor achieves the same bound in expectation. The statement is restricted to inputs in general position, where the hull is simplicial; for a degenerate input one would first apply a symbolic perturbation (such as simulation of simplicity) and then merge coplanar faces of the output, which is not analysed here.

## Expansion

The algorithm follows randomized incremental construction on the dual halfspaces but fixes the insertion order deterministically, in $O(\log n)$ rounds: round $t$ adds $2^t$ halfspaces, chosen by the method of conditional probabilities so that the triangulated current intersection is a *semicutting*, i.e. its *energy* (a sum of high powers of the conflict-list sizes of segments from the origin to its vertices) is at most the expected value for a random sample. Exact conditional expectations are too expensive, so they are replaced by estimates computed from $\varepsilon$-approximations of range spaces of bounded VC-dimension, constructed deterministically. The energy bound gives the same control of structural change and conflict-list work as for random samples, and the upper bound theorem bounds the number of faces, giving the total time.

Key unstated prerequisites needed before this node is ready for formalization:

- Deterministic construction of epsilon-approximations for range spaces of bounded VC-dimension
- Randomized incremental construction of halfspace intersections and its conflict-list analysis
- The method of conditional probabilities with pessimistic estimators
- The upper bound theorem

## Depends on

- [Upper bound theorem (McMullen)](../../../../Combinatorics/polytopes-simplicial-complexes/face-numbers-of-convex-polytopes/upper-bound-theorem.md)
- [Sorting reduces to the planar convex hull problem](../../convex-hull-algorithms/sorting-reduces-to-the-planar-convex-hull-problem.md)
- [Ben-Or's lower bound for algebraic computation trees](../../convex-hull-algorithms/ben-or-s-lower-bound-for-algebraic-computation-trees.md)

## Proof depends on

- [Upper bound theorem (McMullen)](../../../../Combinatorics/polytopes-simplicial-complexes/face-numbers-of-convex-polytopes/upper-bound-theorem.md)
- [Sorting reduces to the planar convex hull problem](../../convex-hull-algorithms/sorting-reduces-to-the-planar-convex-hull-problem.md)
- [Ben-Or's lower bound for algebraic computation trees](../../convex-hull-algorithms/ben-or-s-lower-bound-for-algebraic-computation-trees.md)
- [Expected structural change in randomized incremental construction](../expected-structural-change-in-randomized-incremental-construction.md)
- [ε-sample theorem](../../epsilon-nets-and-epsilon-samples/epsilon-sample-theorem.md)

## Sources

- B. Chazelle, "An optimal convex hull algorithm in any fixed dimension", *Discrete & Computational Geometry* 10 (1993), 377–409, [https://doi.org/10.1007/bf02573985](https://doi.org/10.1007/bf02573985) (main theorem, stated in the abstract and Section 1).
