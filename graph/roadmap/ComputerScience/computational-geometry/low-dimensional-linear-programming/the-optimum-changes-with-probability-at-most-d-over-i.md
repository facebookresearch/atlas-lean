# The optimum changes with probability at most d/i

Let $c \in \mathbb{R}^d$ be an objective vector and $h_1, \dots, h_{d+n}$ constraints $a_j \cdot x \le b_j$ on $x \in \mathbb{R}^d$, with no sign restriction on the coordinates. Assume that for every subset of the constraints containing $h_1, \dots, h_d$ whose feasible region is nonempty, the program of maximizing $c \cdot x$ over it has a unique optimal point, at which exactly $d$ of the subset's constraints are tight (hold with equality). Keep $h_1, \dots, h_d$ first, and insert $h_{d+1}, \dots, h_{d+n}$ in a uniformly random order. For $1 \le i \le n$, let $p_i$ be the probability that the program after the $i$-th randomly ordered constraint is feasible and its optimal point differs from the one before that insertion; an infeasible program has no optimal point and counts as no change. Then $p_i \le d/i$.

## Remarks

The source's claims beyond the statement above. Mount permutes all $i$ halfspaces inserted so far, not only the randomly ordered ones, and states: "Thus, the optimum changes if and only if either one of the $d$ defining halfspaces was the last halfspace inserted. Since all of the $i$ halfspaces are equally likely to be last, this happens with probability $d/i$. Therefore, $p_i = d/i$." (Lecture 7, "Backwards Analysis for Randomized LP").

## Sources

- D. M. Mount, *CMSC 754: Computational Geometry*, lecture notes, University of Maryland, Spring 2020, <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>: Lecture 7, "Backwards Analysis for Randomized LP": the optimum changes if and only if one of the $d$ defining halfspaces was the last inserted, so $p_i = d/i$
