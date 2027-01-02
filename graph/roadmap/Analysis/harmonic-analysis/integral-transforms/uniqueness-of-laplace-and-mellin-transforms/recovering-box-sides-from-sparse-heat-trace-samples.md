# Sparse late heat-trace samples determine the side lengths of a Dirichlet box

Let $D=\prod_{j=1}^d(0,L_j)$ be a rectangular box of unknown finite dimension $d\ge1$ with positive finite side lengths. For the positive Dirichlet Laplacian $-\Delta$ write $Z(t)=\sum_k e^{-t\lambda_k}$, counting eigenvalues with multiplicity. Exact values $Z(t_i)$ at **any** known positive times $t_i\to\infty$ determine $d$ and the entire unordered multiset of side lengths. Thus two such boxes whose heat traces agree at the same times $t_i$, in particular two boxes with identical Dirichlet spectra, differ only by permuting their lengths. The scale of time and the coefficient of $-\Delta$ are fixed; this is uniqueness, not stable reconstruction from noisy data.

## Depends on

- [Dirichlet spectrum of an open set](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/is-dirichlet-spectrum.md)
- [Nonnegative discrete spectrum](../../../partial-differential-equations/p-lya-s-conjecture-on-laplacian-eigenvalues/nonnegative-discrete-spectrum.md)

## Proof depends on

- [Dirichlet eigenvalues of the Laplacian on the unit interval](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-laplacian-eigenvalue.md)
- [The sine Hilbert basis consists of sine functions](../../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis-coe.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

A good expansion links:

- A page stating that the products $\prod_j\sqrt{2/L_j}\sin(\pi m_jx_j/L_j)$, $m_j\ge1$, form an orthonormal basis of $L^2(D)$, each with $-\Delta$-eigenvalue $\sum_j(\pi m_j/L_j)^2$ (the separation itself is Ivrii, §6.6.1, (6.6.4)–(6.6.11), pp. 236–237, and Remark 6.6.2(a,c), p. 237).
- A page stating that the variational Dirichlet eigenvalues of $D$, with multiplicity, are the numbers $\sum_j(\pi m_j/L_j)^2$ over all multi-indices $m\in\{1,2,\dots\}^d$, in increasing order.
- A page for the factorization $Z(t)=\prod_j\sum_{m\ge1}e^{-t(\pi m/L_j)^2}$ for every $t>0$.
- A page stating that for $a>0$ the series $G_a(t)=\sum_{m\ge1}e^{-a(m^2-1)t}$ satisfies $G_a(t)>1$ and $G_a(t)=1+e^{-3at}+O(e^{-8at})$ as $t\to\infty$.
- A page stating that a finite product of such factors with smallest parameter $a$, taken $r$ times, is $1+re^{-3at}+o(e^{-3at})$ as $t\to\infty$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=246), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), for the setting used here: the Dirichlet problem on a rectangle, separated into products of sines with squared spatial wavenumbers, is §6.6.1, (6.6.4)–(6.6.11), printed pp. 236–237, and Remark 6.6.2(a,c), p. 237, notes the same separation in higher dimensions and for the heat equation. The main result is derived here.
