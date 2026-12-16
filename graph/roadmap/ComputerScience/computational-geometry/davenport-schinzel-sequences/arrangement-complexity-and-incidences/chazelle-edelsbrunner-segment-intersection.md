# Chazelle–Edelsbrunner segment intersection reporting in O(n log n + k) time

For n line segments in general position in the plane, all k intersecting pairs, and the planar subdivision the segments induce, can be computed deterministically in O(n log n + k) time and O(n + k) space.

**Theorem (Chazelle and Edelsbrunner, 1992).** Computation is in the real RAM (exact addition, subtraction, multiplication, division and comparison of real numbers at unit cost). Let $S$ be a set of $n \ge 1$ closed line segments in $\mathbb{R}^2$, each given by the coordinates of its two distinct endpoints, in general position: no segment is vertical, no endpoint of a segment lies on another segment, no three segments pass through a common point, and no two distinct points among the endpoints and intersection points have the same $x$-coordinate. Then two segments meet in at most one point, which is a proper crossing, so the intersecting pairs correspond bijectively to the intersection points; let $k$ be their number. There is a deterministic algorithm that reports all $k$ intersecting pairs, constructs the subdivision of the plane induced by $S$, and determines for each endpoint and each intersection point the segment (if any) directly above and directly below it, in $O(n \log n + k)$ worst-case time and $O(n + k)$ space.

Lower bounds are known only in a different model and for unrestricted inputs: the output has size $k$, and when degenerate inputs are allowed, element distinctness reduces to deciding whether two of $n$ segments intersect (map $x_i$ to the vertical segment $\{x_i\} \times [0, 1]$), which therefore needs $\Omega(n \log n)$ operations in Ben-Or's algebraic tree models. In that sense the bound is optimal. No lower bound under the general-position hypothesis above is claimed here.

## Expansion

The algorithm sweeps the plane from left to right but, unlike the Bentley–Ottmann sweep, it builds the vertical decomposition of the segment arrangement incrementally. Logarithmic-cost operations (event queue and search structure updates) are spent only on the $2n$ endpoints. Each intersection point is discovered and processed at amortized constant cost by walking in the part of the decomposition already built. The amortization rests on a combinatorial theorem about line arrangements proved in the paper, which bounds the total length of these walks. Under the general-position hypothesis every intersection point is a proper crossing of exactly two segments and is processed exactly once, so every intersecting pair is reported exactly once. The space bound follows because the stored structure is the decomposition itself, of size $O(n + k)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Vertical (trapezoidal) decompositions of segment arrangements and their $O(n + k)$ size
- The Bentley–Ottmann sweep invariant: segments that intersect are adjacent in the sweep order just before they meet
- The paper's combinatorial bound on walk lengths in line arrangements, which drives the amortized analysis
- Ben-Or's lower bound and the reduction from element distinctness (for the remark on optimality, which concerns degenerate inputs)

## Depends on

- [Bentley–Ottmann plane sweep](../../line-segment-intersection-reporting/bentley-ottmann-plane-sweep.md)
- [Doubly-connected edge list](../../line-segment-intersection-reporting/doubly-connected-edge-list.md)

## Proof depends on

- [Bentley–Ottmann plane sweep](../../line-segment-intersection-reporting/bentley-ottmann-plane-sweep.md)
- [Doubly-connected edge list](../../line-segment-intersection-reporting/doubly-connected-edge-list.md)
- [Ben-Or's lower bound for algebraic decision trees](../../convex-hull-algorithms/ben-or-s-lower-bound-for-algebraic-decision-trees.md)
- [Element distinctness needs Ω(n log n) algebraic operations](../../convex-hull-algorithms/element-distinctness-needs-omega-n-log-n-algebraic-operations.md)

## Sources

- B. Chazelle and H. Edelsbrunner, "An optimal algorithm for intersecting line segments in the plane", *Journal of the ACM* 39(1) (1992), 1–54, [https://doi.org/10.1145/147508.147511](https://doi.org/10.1145/147508.147511) (main theorem, stated in the abstract and introduction).
