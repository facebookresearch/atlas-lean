# Optimal recovery of a half-strip harmonic trace from finitely many measurements

Let $L,h>0$. On the half-strip $0<x<L$, $y>0$, prescribe zero Dirichlet values on the vertical sides. For a finite sine sum $g$ on the bottom edge (a finite linear combination of $\sin(j\pi x/L)$, $j=1,2,\dots$), let $T_hg$ be the trace at height $h$ of its bounded harmonic extension (harmonic inside, continuous up to the edges, zero on the sides and equal to $g$ on the bottom edge). This map extends uniquely to a compact operator on real $L^2(0,L)$ with Lebesgue measure. On the unit ball of that space, the smallest worst-case $L^2$ error for recovering $T_hg$ from $N\ge0$ exact real continuous linear measurements of $g$ is

$$
 e_N(h)=\exp\!\left(-\frac{(N+1)\pi h}{L}\right).
$$

This holds even if each measurement is selected from the earlier answers and the deterministic reconstruction is nonlinear. The first $N$ sine coefficients (for $j=1,\dots,N$) attain the bound. It is also the least operator-norm error among linear approximants of rank at most $N$. Thus for $0<\varepsilon<1$ the least number of measurements for error at most $\varepsilon$ is

$$
 \max\!\left(0,\left\lceil \frac{L}{\pi h}\log(1/\varepsilon)\right\rceil-1\right).
$$

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md)
- [Weak maximum principle for harmonic functions](../../../potential-theory/maximum-principle-for-harmonic-functions/exists-mem-frontier-is-max-on-of-harmoni.md)
- [Eckart–Young theorem in operator norm](../../eigenvalue-inequalities/eckart-young-best-rank-approx-operator-n.md)

## Related topics

- [Finite-rank approximation of compact operators](exists-finite-rank-approx.md): gives existence of finite-rank approximants in operator norm, without the trace map’s exact error or its information bound.

## Expansion

A good expansion links:

- a page solving the half-strip Dirichlet problem with zero side values for a finite sine sum by separation of variables (Ivrii, §6.2.3), giving $T_h$ the factor $e^{-j\pi h/L}$ on the $j$-th sine mode;
- a page stating that a bounded harmonic function on the half-strip, continuous up to the edges and zero on all three edges, vanishes;
- a page stating that a bounded linear map on a dense subspace of a normed space with values in a Banach space has exactly one continuous extension;
- a page stating that a diagonal operator on a Hilbert basis with multipliers tending to zero is compact;
- a page stating that no algorithm of $N$ adaptive linear measurements and any deterministic reconstruction recovers a bounded operator on the unit ball with worst-case error below its $(N+1)$-th singular value;
- [Eckart–Young theorem in operator norm](../../eigenvalue-inequalities/eckart-young-best-rank-approx-operator-n.md), for the rank-at-most-$N$ clause.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=225), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.2.1, Example 4.2.1, (4.2.3)–(4.2.4), printed p. 132, for the Dirichlet interval modes, and §6.2.3, (6.2.18)–(6.2.25), printed pp. 215–216, for the half-strip Dirichlet problem with zero side values and bounded solutions that defines $T_h$.

- D. Krieg, E. Novak and M. Ullrich, *On the power of adaption and randomization*, arXiv:2406.07108v2, §§2–4, Propositions 4 and 10. The Bernstein-number lower bound applies to adaptive linear measurements with arbitrary reconstruction; for the Hilbert ball the corresponding width is the next singular value. Truncating the singular expansion realizes this value and gives the rank bound.

The identification of the half-strip trace operator on the sine basis, its singular values and the resulting numerical thresholds are derived here.
