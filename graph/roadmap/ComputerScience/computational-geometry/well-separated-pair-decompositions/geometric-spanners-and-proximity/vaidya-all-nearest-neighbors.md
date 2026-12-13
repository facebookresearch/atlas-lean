# Vaidya's all-nearest-neighbours algorithm

In any fixed dimension and for any fixed Lp norm, a nearest neighbour of every point of an n-point set can be found for all points together in O(n log n) time, using a box decomposition whose size does not depend on the spread of the points.

**Theorem (Vaidya, 1989).** Let $d \ge 1$ and $p \in [1, \infty]$ be fixed. The model of computation is the real RAM with arithmetic operations and comparisons on coordinates (no floor function), together with unit-cost comparison of two distances $\|x - y\|_p$ and $\|x' - y'\|_p$; for $p = \infty$ and for integer $p$ such a comparison is itself a fixed-degree algebraic test, and for other $p$ it is taken as a primitive operation. There is an algorithm that, given a set $P$ of $n \ge 2$ points in $\mathbb{R}^d$, computes for every $x \in P$ a point $y \in P \setminus \{x\}$ minimizing $\|x - y\|_p$, in $O(n \log n)$ time, the constant depending on $d$.

For $n = 1$ there is no other point, which is why $n \ge 2$ is required. The spread of $P$ (ratio of largest to smallest interpoint distance) does not enter the bound.

## Expansion

*Box decomposition.* Vaidya organizes the points in a hierarchical decomposition into axis-parallel boxes: each internal box is split at the midpoint of its longest side, and the boxes kept in the hierarchy are chosen so that the decomposition has $O(n)$ boxes regardless of the spread of $P$ and is built in $O(n \log n)$ time with coordinate comparisons and midpoint computations only. Shrinking each box to the tight bounding box of its points would not keep aspect ratios bounded: the tight box of $(0,0), (1, \eta)$ has aspect ratio $1/\eta$, and collinear subsets give boxes with sides of length zero. So the bounded-aspect property is not obtained that way, and the packing argument must be applied to the boxes of Vaidya's decomposition, whose sides are controlled by the midpoint-splitting rule.

*Neighbour lists (Vaidya's lemma).* Processing the boxes in order of decreasing size, the algorithm keeps for each box $b$ a list of boxes that may contain the nearest neighbour of some point of $b$. Vaidya's invariant relates the sizes of the listed boxes to that of $b$ and bounds their distances from $b$ by a constant multiple of the size of $b$; under this invariant a packing argument for boxes of comparable size shows that every list has length bounded by a constant depending only on $d$, and the lists of the children of a box are computed from the list of the box and the lists of its neighbours in constant time per box. At the leaves, the nearest neighbour of each point is found among the constantly many candidate points by $L_p$ distance comparisons. The size invariant and the constant bound on the lists are taken from the source; they are not derived here.

Key unstated prerequisites needed before this node is ready for formalization:

- Vaidya's box decomposition with midpoint splits and its linear size independent of the spread
- Vaidya's size and distance invariant for the neighbour lists and the packing lemma for boxes of comparable size
- Nearest neighbours under L_p norms and the distance-comparison primitive

## Depends on

None.

## Proof depends on

- [Packing lemma for quadtree cells](../packing-lemma-for-quadtree-cells.md)
- [The closest pair from a well-separated pair decomposition](../the-closest-pair-from-a-well-separated-pair-decomposition.md)

## Sources

- P. M. Vaidya, "An O(n log n) algorithm for the all-nearest-neighbors problem", *Discrete & Computational Geometry* 4 (1989), 101–115, [https://doi.org/10.1007/bf02187718](https://doi.org/10.1007/bf02187718) (main theorem).
