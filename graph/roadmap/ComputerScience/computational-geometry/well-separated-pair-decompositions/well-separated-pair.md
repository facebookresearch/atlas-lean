# Well-separated pair

Let $d$ be a nonnegative integer. For $s\in\mathbb R$ and finite sets
$A,B\subseteq \mathbb R^d$, $A$ and $B$ are *$s$-well separated* if and only if
$s>0$, $A\cap B=\emptyset$, and there exist centers $a,b\in\mathbb R^d$ and a
common radius $r\ge 0$ with

$$
A\subseteq\overline B(a,r),\qquad B\subseteq\overline B(b,r),\qquad
\forall x\in\overline B(a,r),\ \forall y\in\overline B(b,r),\quad \|x-y\|\ge sr.
$$

Here $\overline B(c,r)$ is the closed Euclidean ball about $c$ of radius $r$.
The gap condition is between the balls, not just their centers. Radius zero
is allowed, and neither side is required to be nonempty.

## Related topics

- [Well-separated pair decomposition](well-separated-pair-decomposition.md)
- [Distances within a well-separated pair](distances-within-a-well-separated-pair.md)

## Sources

- D. M. Mount, *CMSC 754: Computational Geometry*, lecture notes, University of Maryland, Spring 2020, <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>: Lecture 16, “Well Separated Pairs”, p. 99, including the convention allowing radius zero.
