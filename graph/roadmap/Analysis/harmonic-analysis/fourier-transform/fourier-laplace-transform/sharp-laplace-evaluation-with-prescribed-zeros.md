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

- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Expansion

A good expansion links:

- Holomorphy for square-integrable inputs: for $f\in L^2(0,\infty)$, $F$ is holomorphic on $\Re s>0$ and $F^{(k)}(s)=\int_0^\infty(-t)^ke^{-st}f(t)\,dt$.
- The evaluation kernel: $F(z)=\langle e^{-\bar z t},f\rangle$ in $L^2(0,\infty)$, and $\|e^{-\bar z t}\|_2^2=1/(2\Re z)$.
- Transforms of the kernel functions: the Laplace transform of $t^ke^{-\bar a t}$ is $k!/(s+\bar a)^{k+1}$ for $\Re a>0$.
- Extremal vectors in a Hilbert space: for $r\ne0$ in a subspace $S$, the maximum of $|\langle r,f\rangle|$ over the unit ball of $S$ is $\|r\|$, attained exactly at the unimodular multiples of $r/\|r\|$.
- [Partial fraction decomposition over $\mathbb{C}$](../../../../Algebra/polynomials/partial-fraction-decomposition/rat-func-partial-fractions-complex.md)
- [Holomorphy of the Laplace transform under an exponential bound](../../integral-transforms/laplace-transform/differentiable-on-laplace-of-norm-le-exp.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.2.B, “Laplace transform”, (5.2.B.7), printed p. 193, for the right-half-plane convention of the Laplace transform.



- J. R. Partington, *Nearly Invariant Subspaces and their Applications*, Cambridge University Press (2026), Chapter 1, §1.1: (1.3), p. 4, gives the half-plane Paley–Wiener map and its norm; (1.8)–(1.9), p. 5, identify the evaluation kernel and give the kernel for a closed subspace by orthogonal projection. These supply the unconstrained case.

The projected kernel for the prescribed zeros with multiplicity, the resulting constrained maximum and its extremizers are computed here.
