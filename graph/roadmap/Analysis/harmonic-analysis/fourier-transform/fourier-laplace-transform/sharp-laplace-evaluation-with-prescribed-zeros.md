# Sharp evaluation of a one-sided Laplace transform with prescribed zeros

For $f\in L^2(0,\infty;\mathbb C)$ write $F(s)=\int_0^\infty e^{-st}f(t)\,dt$ on $\Re s>0$. Fix distinct $a_1,\ldots,a_m$ in this half-plane and positive integers $d_1,\ldots,d_m$. Impose $F^{(k)}(a_j)=0$ for $0\le k<d_j$ and put

$$
 B(s)=\prod_{j=1}^m\left(\frac{s-a_j}{s+\overline{a_j}}\right)^{d_j}.
$$

For every $z$ in the right half-plane outside the prescribed nodes the sharp evaluation bound on the constrained unit ball is

$$
 \max_{\|f\|_2\le1,\ F^{(k)}(a_j)=0\ (k<d_j)} |F(z)|=\frac{|B(z)|}{\sqrt{2\Re z}}.
$$

The extremizing transforms are exactly $F(s)=\omega\sqrt{2\Re z}\,B(s)/(s+\bar z)$, $|\omega|=1$. For an empty list this gives the unrestricted norm. At a prescribed node the maximum is zero and the asserted description of the extremizers does not apply.

## Depends on

- [The one-sided Laplace transform](../../integral-transforms/laplace-transform/laplace.md): we use the undivided integral on positive time, with no Fourier normalization factor.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the input norm is for Lebesgue measure on the half-line; functions equal almost everywhere represent the same input.
- [Complex derivative at a point](../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/complex-derivative.md): $F^{(k)}$ is the $k$-th iterated complex derivative of $F$, which is holomorphic on the open right half-plane.
- [Holomorphic function](../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [Projected kernel for Laplace transforms with prescribed zeros](kernel-for-laplace-transforms-with-prescribed-zeros.md), for the function $r_z$ with $F(z)=\langle r_z,f\rangle$ for all admissible $f$, its transform and its norm
- [Largest value of an inner product on the unit ball of a subspace](../../../hilbert-spaces/largest-value-of-an-inner-product-on-the-unit-ball-of-a-subspace.md), for the maximum and the extremizers
- [Laplace transform of square-integrable inputs](../../integral-transforms/laplace-transform/laplace-transform-of-square-integrable-inputs.md), for the derivatives $F^{(k)}(a_j)$

## Expansion

The steps of the proof have pages, listed above. It remains to look for a published form of the maximum for prescribed zeros with multiplicity, and to compare the statement and the extremizers with it.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.2.B, “Laplace transform”, (5.2.B.7), printed p. 193, for the right-half-plane convention of the Laplace transform.



- J. R. Partington, *Nearly Invariant Subspaces and their Applications*, Cambridge University Press (2026), Chapter 1, §1.1: (1.3), p. 4, gives the half-plane Paley–Wiener map and its norm; (1.8)–(1.9), p. 5, identify the evaluation kernel and give the kernel for a closed subspace by orthogonal projection. These supply the unconstrained case.

The projected kernel for the prescribed zeros with multiplicity, the resulting constrained maximum and its extremizers are computed here.
