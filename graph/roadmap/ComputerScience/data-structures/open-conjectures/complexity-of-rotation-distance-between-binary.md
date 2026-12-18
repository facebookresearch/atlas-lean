# Complexity of Rotation Distance Between Binary Trees

Is there a polynomial-time algorithm that, given two binary trees with $n$ internal nodes and an integer $k$, decides whether one can be turned into the other by at most $k$ rotations, or is this problem NP-complete?

**Question.** For $n\ge 1$ let $\mathcal{B}_n$ be the set of binary trees with $n$ internal nodes, each internal node having an ordered left and right child, read as binary search trees on the keys $1,\dots,n$ in symmetric order. A rotation at an edge between an internal node $u$ and its internal child $v$ makes $v$ the parent of $u$, moving the middle subtree from $v$ to $u$, and preserves the symmetric order. The rotation distance $d(S,T)$ of $S,T\in\mathcal{B}_n$ is the least number of rotations transforming $S$ into $T$; it is finite, and by Sleator, Tarjan and Thurston it equals the flip distance between the corresponding triangulations of a convex $(n+2)$-gon. The decision problem ROTATION DISTANCE has input $(S,T,k)$ with $S,T\in\mathcal{B}_n$ encoded in $O(n)$ bits and $k\ge 0$ in binary, and accepts exactly when $d(S,T)\le k$.

The problem lies in NP, because $d(S,T)\le 2n-6$ for $n\ge 11$, so a shortest rotation sequence is a polynomial-size certificate. Is ROTATION DISTANCE in P, is it NP-complete, or is it neither (assuming P $\ne$ NP)? The search version asks for a shortest rotation sequence.

## Depends on

- [The complexity class P](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [The complexity class NP](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)

## Proof depends on

None.

## What would settle it

A deterministic polynomial-time algorithm computing $d(S,T)$ for all $S,T\in\mathcal{B}_n$ places the problem in P. A polynomial-time many-one reduction from an NP-complete problem to ROTATION DISTANCE (equivalently, to flip distance of convex polygon triangulations) proves NP-completeness.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Sleator, Tarjan and Thurston prove the correspondence with polygon flips and the bound $2n-6$ for large $n$; Pournin proves that the diameter equals $2n-6$ for every $n\ge 11$. Cleary and St. John show that the problem is fixed-parameter tractable in $k$, via a linear kernel. For triangulations of general point sets the flip distance problem is NP-complete (Lubiw and Pathak; see [FLIP DISTANCE OF POINT-SET TRIANGULATIONS is NP-complete](../../../TheoryOfComputation/np-completeness/paths-cycles-and-subgraphs/flip-distance-of-point-set-triangulations/flip-distance-point-set-triangulation-np.md)), but those reductions use point sets not in convex position. A 2026 preprint by Dorfer claims that deciding the flip distance between two triangulations of a convex polygon, the decision problem equivalent to rotation distance between binary trees, is NP-complete; as of 2026-12-12 no refereed acceptance of it is verified.

## Sources

- D. D. Sleator, R. E. Tarjan and W. P. Thurston, "Rotation distance, triangulations, and hyperbolic geometry", *Journal of the American Mathematical Society* 1(3) (1988), [publication record](https://collaborate.princeton.edu/en/publications/rotation-distance-triangulations-and-hyperbolic-geometry/).
- L. Pournin, "The diameter of associahedra", *Advances in Mathematics* 259 (2014), [arXiv:1207.6296](https://arxiv.org/abs/1207.6296).
- S. Cleary and K. St. John, "Rotation distance is fixed-parameter tractable", *Information Processing Letters* 109 (2009), [arXiv:0903.0197](https://arxiv.org/abs/0903.0197): poses the polynomial-time question.
- A. Lubiw and V. Pathak, "Flip distance between two triangulations of a point set is NP-complete", *Computational Geometry* 49 (2015), [arXiv:1205.2425v1](https://arxiv.org/abs/1205.2425v1).
- J. Dorfer, "Flip Distance Between Triangulations of Convex Polygons is NP-Complete", [arXiv:2602.22874v2](https://arxiv.org/abs/2602.22874v2) (2026), unrefereed preprint.
