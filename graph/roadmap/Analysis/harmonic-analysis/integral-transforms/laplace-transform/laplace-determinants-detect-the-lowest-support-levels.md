# Large-time Laplace determinants recover the lowest distinct support levels

Let $\mu$ be a nonzero finite positive Borel measure on $[0,\infty)$ with closed support $S$. Fix $h>0$. From its Laplace transform $L(t)=\int e^{-t x}d\mu(x)$ at $t\ge0$, form $D_0(t)=1$ and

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

- [The one-sided Laplace transform](laplace.md): the exponential kernel is evaluated on the positive real parameter axis, including the finite value $L(0)$ because $\mu$ is finite.
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](uniqueness-of-laplace-transforms-for-finite-nonn.md): here the Laplace data are integrals against a measure, not necessarily a density. Membership $x\in S$ means every relative open neighborhood of $x$ in the half-line has positive mass. The complement of $S$ has zero mass: it is a union of null open sets from a countable base.

## Proof depends on

- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md): put $v(x)=e^{-h x}$ and $d\nu_t(x)=e^{-tx}d\mu(x)$. The data matrix is the Gram matrix of $1,v,\ldots,v^{m-1}$ in $L^2(\nu_t)$. Its determinant equals $1/m!$ times the integral of $\det[v(x_j)^i]_{0\le i<m,1\le j\le m}^2$ against $\nu_t^{\otimes m}$. Indeed expand both determinants in the square: permutation of the integration variables fixes the first permutation at the identity, giving $m!$ equal sums; each remaining signed term factors into a product of one-variable moments, exactly the determinant expansion. The factors are bounded by one and the measure is finite, so each product integration is justified.
- [Generalized factorial matrices: decomposition, determinant and inverse](../../../../LinearAlgebra/determinants-and-matrix-identities/generalized-factorial-matrices/pan-vandermonde-general.md): the ordinary Vandermonde formula gives the squared product $V^2=\prod_{i<j}(v(x_j)-v(x_i))^2$, which vanishes on collisions. The product measure and integrand are symmetric, hence the integral over strictly ordered tuples equals $1/m!$ of the full integral (the collision contribution is zero even for atomic measures). Thus $D_m(t)=\int_{x_1<\cdots<x_m}e^{-t\sum x_j} V^2\,d\mu^{\otimes m}$. This vanishes when the support has too few distinct points. Otherwise pick $m$ ordered support points and disjoint bounded intervals about them with positive mass and separated closures. The squared product has a positive lower bound there, yielding positivity. Intervals at zero are understood relative to the half-line.
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/lintegral-lintegral-swap.md): call the infimum of ordered support sums $B$. Since $0\le V^2\le1$, the integral is at most $\mu([0,\infty))^m e^{-tB}$. For any $\epsilon>0$ choose distinct support points whose sum is below $B+\epsilon/2$, then shrink disjoint neighborhoods as above so that all sums are at most $B+\epsilon$. Their product mass times the lower bound on $V^2$ is a constant $c_\epsilon>0$, independent of $t$. Thus $D_m(t)\ge c_\epsilon e^{-t(B+\epsilon)}$. Taking logarithms, dividing by $-t$ and letting $\epsilon\downarrow0$ proves the rate formula with $B$. Every strictly ordered tuple has $x_j\ge a_j$ by counting. Conversely, for each $j$ there are at least $j$ support points in $[0,a_j+\epsilon]$ by the definition of infimum. Choose one not previously used at each step and sort the resulting $m$ points. Their sum is at most $\sum a_j+m\epsilon$, proving $B=\sum a_j$. In particular an initial finite list of isolated support points is recovered in order until a nonisolated lower level is encountered. At a right-accumulated level with $k$ predecessors, a cutoff strictly below it has at most $k$ points and any cutoff strictly above it has infinitely many. This proves the claimed repetition and accounts for absence of further distinct levels in the rate differences beyond such a threshold.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): on ordered support tuples, $e^{-t(\sum x_j-B)}V^2$ is bounded by one and tends to $V^2$ on the level $\sum x_j=B$ and to zero elsewhere. The product measure is finite. Equality of the sum forces every $x_j=a_j$ because all coordinate differences are nonnegative. Repeated levels therefore give no ordered tuple; for distinct levels its only possible contribution is the single tuple of those points, of product mass $\prod_j\mu(\{a_j\})$. This gives the stated leading coefficient and also covers a zero mass at any one of the points.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=203), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §5.2.B, (5.2.B.7), printed p. 193, for the sign and parameter convention of the one-sided exponential kernel for functions. The measure determinant identity, large-time rates, level recovery and repetition, rank cutoff, and leading coefficient are deductions here.
