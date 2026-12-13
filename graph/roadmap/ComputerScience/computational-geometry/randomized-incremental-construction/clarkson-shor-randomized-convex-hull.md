# Clarkson–Shor randomized convex hull algorithm

Randomized incremental construction with conflict lists computes the convex hull of n points in general position in fixed dimension d at least three in expected time n log n for d = 3 and n to the floor of d/2 for d at least four, for every input.

**Theorem (Clarkson and Shor, 1989).** Let $d \ge 3$ be fixed. Running times are in the real RAM model (exact arithmetic on real numbers at unit cost). There is a Las Vegas randomized incremental algorithm that, given a set of $n \ge d + 1$ points in $\mathbb{R}^d$ in general position (no $d + 1$ on a common hyperplane, so the hull is a full-dimensional simplicial polytope), computes the facial structure (all faces and their incidences) of their convex hull in expected time $O(n \log n)$ if $d = 3$ and $O(n^{\lfloor d/2 \rfloor})$ if $d \ge 4$. The expectation is over the algorithm's random insertion order only and the bound holds for every such input. The source states it for the dual problem, the intersection of $n$ nondegenerate halfspaces (no $d + 1$ bounding hyperplanes through a common point), to which the hull problem reduces by polarity about an interior point such as the centroid of $d + 1$ input points.

For $d \ge 4$ the bound is worst-case optimal, since by the upper bound theorem the hull of $n$ points can have $\Theta(n^{\lfloor d/2 \rfloor})$ faces (cyclic polytopes). A deterministic algorithm with the same worst-case bound was later given by Chazelle (1993). The statement is restricted to inputs in general position, where the hull is simplicial; for a degenerate input one would first apply a symbolic perturbation (such as simulation of simplicity) and then merge coplanar faces of the output, which is not analysed here.

## Expansion

Insert the halfspaces in random order, maintaining the current intersection $P(R)$ (its incidence graph) and a conflict graph between the uninserted halfspaces and the edges of $P(R)$ they do not contain. Inserting $H$ deletes the conflicting edges with both endpoints outside $H$, cuts the others, and creates the new edges on the bounding hyperplane of $H$, whose conflict lists are found among those of the cut edges; the work is proportional to the total size of the conflict lists involved. The general randomized incremental theorem (Theorem 3.9, with edges defined by $b = d + 1$ halfspaces) bounds the expected work by $O(n \sum_{r \le n} \tau_0(r)/r^2)$ with $\tau_0(r) = O(r^{\lfloor d/2 \rfloor})$ by the upper bound theorem, which sums to $O(n \log n)$ for $d = 3$ and to $O(n^{\lfloor d/2 \rfloor})$ for $d \ge 4$.

Key unstated prerequisites needed before this node is ready for formalization:

- Configuration spaces and the Clarkson–Shor bound on expected structural change
- Conflict graphs between uninserted halfspaces and current edges
- The upper bound theorem for the number of faces of a polytope
- Polarity between hulls of point sets and intersections of halfspaces containing the origin

## Depends on

- [Configuration space](configuration-space.md)
- [Upper bound theorem (McMullen)](../../../Combinatorics/polytopes-simplicial-complexes/face-numbers-of-convex-polytopes/upper-bound-theorem.md)

## Proof depends on

- [Configuration space](configuration-space.md)
- [Upper bound theorem (McMullen)](../../../Combinatorics/polytopes-simplicial-complexes/face-numbers-of-convex-polytopes/upper-bound-theorem.md)
- [Expected structural change in randomized incremental construction](expected-structural-change-in-randomized-incremental-construction.md)
- [Expected number of conflicts in randomized incremental construction](expected-number-of-conflicts-in-randomized-incremental-construction.md)

## Sources

- K. L. Clarkson and P. W. Shor, "Applications of random sampling in computational geometry, II", *Discrete & Computational Geometry* 4 (1989), 387–421, [https://doi.org/10.1007/bf02187740](https://doi.org/10.1007/bf02187740) (Theorems 4.7 and 4.8 in Section 4.2, with Theorem 3.9).
