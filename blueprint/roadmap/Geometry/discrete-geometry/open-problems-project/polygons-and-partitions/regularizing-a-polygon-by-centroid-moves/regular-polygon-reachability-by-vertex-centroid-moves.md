# Can vertex-centroid moves make a polygon regular?

Given a planar polygon, can a finite sequence of vertex-centroid moves transform it into a regular polygon? Each move acts on one vertex using the arithmetic mean of the current vertex positions. Vertices can be chosen in any order and can move more than once. See the [move rule](README.md#the-move-rule) for the conventions used to describe variants of the question.

## Depends on

- [Centroid](../../../../../ComputerScience/machine-learning/unsupervised-learning/k-means-clustering/centroid.md), for the arithmetic mean of the current vertex positions.

## Proof depends on

The question does not assume an answer.

## Expansion

State separately whether the entire motion must remain within simple polygons and whether the moves must be positive. Specify what happens when the chosen vertex is already at the centroid. The area-centroid variant is a different move rule.

## Remarks

Guan's October 23, 2026 preprint distinguishes two settings. Its Theorem 1 claims that two simple labeled polygons with the same number of vertices can be connected through simple polygons by finitely many positive vertex-centroid moves exactly when they have the same orientation. This setting allows straight angles.

Its Corollary 2 concerns arbitrary labeled planar configurations with at least three vertices, allowing repeats and self-intersections and imposing no constraint during the motion. The target is a nondegenerate regular polygon with the labels in cyclic order. It claims reachability exactly for noncollinear configurations under the immobile convention, and for every configuration under the permissive convention. These are attributed preprint claims, not a settled theorem entry here.

## Sources

- [The Open Problems Project, problem 60](https://topp.openproblem.net/p60), for the regularization question.
- Yongjie Guan, [*Exact Reachability under Vertex- and Area-Centroid Control*](https://arxiv.org/html/2607.22981v3), arXiv:2607.22981v3 (October 23, 2026), Section 1, Theorem 1 and Corollary 2.
