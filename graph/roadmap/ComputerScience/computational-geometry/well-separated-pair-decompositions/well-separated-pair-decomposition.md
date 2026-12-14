# Well-separated pair decomposition

Let $d$ be a nonnegative integer, $P$ a finite subset of $\mathbb R^d$, and
$F=\{\{A_1,B_1\},\ldots,\{A_m,B_m\}\}$ a finite set of unordered blocks, each
block consisting of two finite point sets. Write $A\otimes B$ for the set of
[unordered cross-pairs](distinct-unordered-cross-pairs.md) $\{a,b\}$ with $a\in A$,
$b\in B$, and $a\ne b$.

$F$ is an *$s$-well-separated pair decomposition* ($s$-WSPD) of $P$ if and only if:

1. $s>0$.
2. In each block $\{A_i,B_i\}\in F$, both sides are contained in $P$ and are
   [$s$-well separated](well-separated-pair.md): they are disjoint and are contained
   in closed balls of a common radius $r\ge 0$ with every point of one ball at
   distance at least $sr$ from every point of the other.
3. Their cross-pairs cover exactly the distinct unordered pairs in $P$:
   $\bigcup_{i=1}^{m} A_i\otimes B_i=P\otimes P$.

The size is $m=|F|$, the number of blocks. Different blocks may cover the same
point pair. There is no nonemptiness requirement on a side or on $F$; the
positivity of $s$ is required even when $F$ is empty.

## Related topics

- [WSPD criterion by covering each point pair](is-well-separated-pair-decomposition-iff.md)
- [Existence of linear-size well-separated pair decompositions](existence-of-linear-size-well-separated-pair-decompositions.md)

## Sources

- D. M. Mount, *CMSC 754: Computational Geometry*, lecture notes, University of Maryland, Spring 2020, <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>: Lecture 16, “Well Separated Pairs” and “Well Separated Pair Decomposition”, pp. 99–100, conditions (1)–(4) and the distinction between covers and partitions.
