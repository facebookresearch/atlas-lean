# Large-time Laplace determinants recover the lowest distinct support levels

Let $\mu$ be a nonzero finite positive Borel measure on $[0,\infty)$ with closed support $S$ (the points of $[0,\infty)$ all of whose relatively open neighborhoods in $[0,\infty)$ have positive mass). Fix $h>0$. From its Laplace transform $L(t)=\int e^{-t x}d\mu(x)$ at $t\ge0$, form $D_0(t)=1$ and

$$
 D_m(t)=\det[ L(t+(i+j)h)]_{0\le i,j<m}\qquad (m\ge1).
$$

If $S$ has fewer than $m$ points then $D_m(t)=0$ for every $t$; otherwise $D_m(t)>0$ for every $t$. In the latter case set $a_j=\inf\{r\ge0:\#(S\cap[0,r])\ge j\}$ for $1\le j\le m$. With $\beta_0=0$, one has

$$
 \beta_m:=\lim_{t\to\infty}-t^{-1}\log D_m(t)
 =\inf_{x_1<\cdots<x_m,\ x_j\in S}\sum_{j=1}^m x_j
 =\sum_{j=1}^m a_j.
$$

Thus $\beta_j-\beta_{j-1}$ recovers the $j$th lower level, independently of $h$. If exactly $k$ support points lie below a level $a\in S$ approached by support points from above, then $a_{k+1}=a_{k+2}=\cdots=a$. This repetition does **not** count multiplicity of an atom. The leading coefficient is

$$
 \lim_{t\to\infty} e^{\beta_m t}D_m(t)=\begin{cases}
 \displaystyle\prod_{j=1}^m\mu(\{a_j\})\prod_{i<j}(e^{-h a_j}-e^{-h a_i})^2,& a_1<\cdots<a_m,\\
 0,&\text{if any two levels coincide.}
 \end{cases}
$$

The distinctness condition is vacuous for $m=1$. At a distinct but non-atomic last level the formula still gives zero.

## Depends on

- [The one-sided Laplace transform](laplace.md)
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](uniqueness-of-laplace-transforms-for-finite-nonn.md)

## Proof depends on

- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
- [Generalized factorial matrices: decomposition, determinant and inverse](../../../../LinearAlgebra/determinants-and-matrix-identities/generalized-factorial-matrices/pan-vandermonde-general.md)
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

A good expansion links:

- The Heine-type identity $D_m(t)=\int_{x_1<\cdots<x_m}e^{-t\sum_lx_l}\prod_{l<l'}(e^{-hx_{l'}}-e^{-hx_l})^2\,d\mu^{\otimes m}(x)$ for the Hankel determinants of the Laplace transform (no page yet).
- The closed support of a finite measure carries all its mass (no page yet).
- The infimum of $x_1+\cdots+x_m$ over strictly increasing $m$-tuples of points of $S$ equals $a_1+\cdots+a_m$ (no page yet).
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md)
- [Generalized factorial matrices: decomposition, determinant and inverse](../../../../LinearAlgebra/determinants-and-matrix-identities/generalized-factorial-matrices/pan-vandermonde-general.md)
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=203), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.2.B, (5.2.B.7), printed p. 193, for the sign and parameter convention of the one-sided exponential kernel, here integrated against a measure. The main result is derived here.
