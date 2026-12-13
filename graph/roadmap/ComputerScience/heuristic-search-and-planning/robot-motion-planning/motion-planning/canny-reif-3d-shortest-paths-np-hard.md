# Canny–Reif: three-dimensional Euclidean shortest paths are NP-hard

Deciding whether two points of three-space can be joined by a path of Euclidean length at most a given bound that avoids the interior of a polyhedral obstacle set with rational coordinates is NP-hard.

**Theorem (Canny and Reif, 1987).** Consider the decision problem 3D-SHORTEST-PATH. An instance consists of a finite list of closed tetrahedra in $\mathbb{R}^3$, each given by four affinely independent vertices with rational coordinates, whose union is the obstacle set $O$; two points $s, t \in \mathbb{R}^3 \setminus \operatorname{int} O$ with rational coordinates; and a rational number $L \ge 0$; all numbers are written in binary and the instance size is the total bit length. The question is whether there is a rectifiable path $\gamma : [0, 1] \to \mathbb{R}^3 \setminus \operatorname{int} O$ with $\gamma(0) = s$, $\gamma(1) = t$ and Euclidean length at most $L$. Paths may touch the boundary $\partial O$ but may not meet the interior of the union $O$; when $s$ and $t$ lie in the same path component of the closed set $\mathbb{R}^3 \setminus \operatorname{int} O$ the minimum length is attained. Then 3D-SHORTEST-PATH is NP-hard: there is a polynomial-time many-one reduction from 3-SAT to it.

The source states the result for polyhedral obstacles; its reduction builds thin polyhedral plates with slits, which are finite unions of rational boxes and therefore of rational tetrahedra, so the encoding above is no restriction. Membership of 3D-SHORTEST-PATH in NP is not claimed (comparing a sum of square roots with $L$ is not known to be easy). The same paper also shows that the number of combinatorially distinct shortest paths from one source can be exponential, and applies its path-encoding technique to two-dimensional motion planning among moving obstacles with a velocity bound; those results are not stated here.

## Expansion

The reduction is from 3-SAT with variables $x_1, \dots, x_m$ and clauses $C_1, \dots, C_q$. Canny and Reif encode a truth assignment in the homotopy class of a path. A *path splitter* is a pair of thin parallel plates with slits arranged so that every family of nearly shortest paths entering it is split into two families of equal length that leave through different slits; a stack of $m$ splitters therefore produces $2^m$ families of $s$–$t$ paths of almost equal length, the family of a path recording one bit per variable. *Literal filters* and *clause filters*, again plates with slits whose positions depend on the formula, are placed after the splitters so that every path in a family whose assignment falsifies some clause $C_j$ must make a detour that is longer by at least a fixed amount $\eta > 0$, while the families of satisfying assignments are not lengthened. The threshold $L$ is a rational number strictly between the common length $\ell_0$ of the satisfying families and $\ell_0 + \eta$; the gadget dimensions are rationals of polynomial bit length chosen so that $\ell_0$ and $\eta$ are controlled precisely enough for such an $L$ to be written down in polynomial time. Then a path of length at most $L$ exists if and only if the formula is satisfiable.

For a formalization one needs the existence of shortest paths in closed polyhedral domains, the fact that they are polygonal with bends only on edges and vertices of $O$, quantitative length estimates for paths through each gadget, and the composition of polynomial-time reductions.

Key unstated prerequisites needed before this node is ready for formalization:

- 3-SAT is NP-hard, and NP-hardness transfers along polynomial-time many-one reductions
- Existence and polygonal structure of shortest paths in the closure of the complement of a polyhedral set
- Path splitters, literal filters and clause filters: length estimates for nearly shortest paths through plates with slits
- Choice of a rational threshold separating the lengths of satisfying and falsifying path families

## Depends on

- [3SAT is NP-hard](../../../../TheoryOfComputation/np-completeness/satisfiability/3-satisfiability/sat3-dec-np-hard.md)
- [NP-hardness transfers along reductions](../../../../TheoryOfComputation/np-completeness/satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Proof depends on

- [3SAT is NP-hard](../../../../TheoryOfComputation/np-completeness/satisfiability/3-satisfiability/sat3-dec-np-hard.md)
- [NP-hardness transfers along reductions](../../../../TheoryOfComputation/np-completeness/satisfiability/3-satisfiability/np-hard-of-poly-many-one-red.md)

## Sources

- J. Canny and J. Reif, "New lower bound techniques for robot motion planning problems", *Proceedings of the 28th IEEE Symposium on Foundations of Computer Science* (FOCS 1987), 49–60, [https://doi.org/10.1109/sfcs.1987.42](https://doi.org/10.1109/sfcs.1987.42) (NP-hardness of the single-source single-destination three-dimensional shortest path problem, stated in the abstract and introduction).
