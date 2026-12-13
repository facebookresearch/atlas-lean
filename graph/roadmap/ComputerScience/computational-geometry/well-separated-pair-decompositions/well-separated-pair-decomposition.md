# Well-separated pair decomposition

Let $s > 0$. Two finite sets $A, B \subset \mathbb{R}^d$ are *$s$-well separated* if they are disjoint and are contained in two closed Euclidean balls of a common radius $r \ge 0$ such that every point of one ball is at distance at least $sr$ from every point of the other. For sets $A$ and $B$ let $A \otimes B = \{\{a, b\} : a \in A, b \in B, a \ne b\}$. An *$s$-well separated pair decomposition* ($s$-WSPD) of a finite set $P \subset \mathbb{R}^d$ is a finite set $\{\{A_1, B_1\}, \dots, \{A_m, B_m\}\}$ of unordered pairs of subsets of $P$ such that $A_i$ and $B_i$ are $s$-well separated for each $i$, and $\bigcup_{i=1}^m A_i \otimes B_i = P \otimes P$; different pairs may cover the same element of $P \otimes P$. Its *size* is $m$. For $s \le 0$ no two sets are $s$-well separated and no collection is an $s$-WSPD, not even the empty one.

## Sources

- D. M. Mount, *CMSC 754: Computational Geometry*, lecture notes, University of Maryland, Spring 2020, <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>: Lecture 16, "Well Separated Pairs" and "Well Separated Pair Decomposition": $s$-well separated sets and conditions (1)–(4) of an $s$-WSPD, pp. 99–100; Mount defines these for $s > 0$, and the convention for $s \le 0$ is the statement's.
