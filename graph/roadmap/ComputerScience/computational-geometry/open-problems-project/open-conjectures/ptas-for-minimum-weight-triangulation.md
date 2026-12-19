# PTAS for Minimum-Weight Triangulation (MWT)

For every fixed $\varepsilon>0$, is there a polynomial-time algorithm that, given a finite planar point set $P$, outputs a triangulation of $P$ whose total edge length is at most $1+\varepsilon$ times the minimum?

**Question.** Let $P\subset\mathbb{R}^2$ be a set of $n\ge 3$ points, not all collinear, with rational coordinates. A triangulation of $P$ is a maximal set of straight-line segments with endpoints in $P$ whose relative interiors are pairwise disjoint and contain no point of $P$; equivalently, a subdivision of the convex hull of $P$ into triangles whose vertex set is exactly $P$ (no Steiner points). Its weight $w(T)$ is the sum of the Euclidean lengths of its edges, and $\mathrm{MWT}(P)=\min_T w(T)$. Is there, for every rational $\varepsilon>0$, an algorithm $\mathcal{A}_\varepsilon$ that runs in time polynomial in $n$ (with the degree allowed to depend on $\varepsilon$) and outputs a triangulation $T$ of $P$ with

$$
w(T)\le(1+\varepsilon)\,\mathrm{MWT}(P)?
$$

Time is counted in the real RAM model with exact square roots; the output is a combinatorial triangulation, so the question does not require comparing sums of square roots exactly.

## Depends on

- [Minimum-weight triangulations](../polygon-and-surface-algorithms/minimum-weight-triangulations.md)

## Proof depends on

None.

## What would settle it

A family of algorithms $\mathcal{A}_\varepsilon$ as above settles the question positively. A proof that, for some fixed $\varepsilon>0$, no polynomial-time algorithm achieves ratio $1+\varepsilon$ unless P $=$ NP settles it negatively; because a quasi-polynomial-time approximation scheme exists, such a hardness result would also place NP in quasi-polynomial time, so a negative answer is not expected under standard assumptions.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Computing a minimum-weight triangulation is NP-hard (Mulzer and Rote). Remy and Steger give a quasi-polynomial-time approximation scheme and leave a polynomial-time scheme open. Constant-factor polynomial-time approximations are known (Levcopoulos and Krznaric).

## Sources

- W. Mulzer and G. Rote, "Minimum-weight triangulation is NP-hard", *Journal of the ACM* 55(2) (2008), [doi:10.1145/1346330.1346336](https://doi.org/10.1145/1346330.1346336).
- J. Remy and A. Steger, "A quasi-polynomial time approximation scheme for minimum weight triangulation", *Journal of the ACM* 56(3) (2009), [doi:10.1145/1516512.1516517](https://doi.org/10.1145/1516512.1516517).
- C. Levcopoulos and D. Krznaric, "Quasi-greedy triangulations approximating the minimum weight triangulation", *Journal of Algorithms* 27(2) (1998).
- [The Open Problems Project, problem 1](https://topp.openproblem.net/p1) (problem list, cited beside the refereed sources).
