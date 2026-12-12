# NP-Hardness of the Discretizable Molecular Distance Geometry Problem

Deciding whether an ordered weighted graph satisfying the discretizability axioms has a realization in three-space is NP-hard, yet all its realizations can be enumerated exactly by branch-and-prune on a binary tree of depth $n-3$.

An instance of the discretizable molecular distance geometry problem (DMDGP) consists of a finite simple graph $G=(V,E)$ with a vertex order $v_1,\dots,v_n$, $n\ge 4$, and edge weights $\delta:E\to(0,\infty)$, such that

1. $v_1,v_2,v_3$ are pairwise adjacent and $\delta(v_1v_3)<\delta(v_1v_2)+\delta(v_2v_3)$;
2. for every $i\ge 4$, the vertices $v_{i-3},v_{i-2},v_{i-1}$ are adjacent to $v_i$, and $\delta(v_{i-3}v_{i-1})<\delta(v_{i-3}v_{i-2})+\delta(v_{i-2}v_{i-1})$.

    The question is whether there is a realization $x:V\to\mathbb{R}^3$ with $\|x(u)-x(v)\|=\delta(uv)$ for every $uv\in E$.

    **Theorem.**

1. The DMDGP is NP-hard.
2. Fix a realization $x(v_1),x(v_2),x(v_3)$ of the initial triangle. For $i\ge 4$, if a partial realization of $v_1,\dots,v_{i-1}$ has $x(v_{i-3}),x(v_{i-2}),x(v_{i-1})$ non-collinear (which holds whenever all three triangle inequalities among their distances are strict), then it extends to at most two positions of $x(v_i)$ satisfying the three distances to $v_{i-3},v_{i-2},v_{i-1}$. Under this non-collinearity at every level, the realizations extending the fixed triangle are finite in number, at most $2^{n-3}$, and the branch-and-prune algorithm, which branches on the two candidate positions and discards any candidate violating an edge $v_jv_i$ with $j<i-3$, lists all of them.

## Context

Protein backbones admit vertex orders in which every atom is at known distances from its three predecessors, which discretizes the continuous search for conformations into a binary tree. The hardness result shows that even this structured molecular distance geometry problem is intractable in the worst case.

## Depends on

None.

## Proof depends on

None.

## Expansion

NP-hardness is proved by a polynomial reduction from Subset-Sum: a chain of rigid triangles is built so that each branching corresponds to choosing the sign of one integer, and a closing pruning distance is attained exactly when the signed sum vanishes. The two-position claim holds because the set of points at prescribed distances from three non-collinear points is the intersection of three spheres whose centers span a plane, which is empty, a single point, or a pair of points mirror-symmetric in that plane. Induction on $i$ then bounds the realizations by $2^{n-3}$, and depth-first search over the tree with pruning edges checked at each level returns all of them. Needed prerequisites: an encoding of real edge weights for complexity statements (for example rational squared distances), the Subset-Sum reduction gadget, the three-sphere intersection lemma, and the correctness of tree enumeration.

## Sources

- [C. Lavor, L. Liberti, N. Maculan, A. Mucherino, The discretizable molecular distance geometry problem, Computational Optimization and Applications 52 (2012) 115-146](https://doi.org/10.1007/s10589-011-9402-6)
