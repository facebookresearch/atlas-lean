# Optimal recovery of a half-strip harmonic trace from finitely many measurements

Let $L,h>0$. On the half-strip $0<x<L$, $y>0$, prescribe zero Dirichlet values on the vertical sides. For a finite sine sum $g$ on the bottom edge, let $T_hg$ be the trace at height $h$ of its bounded harmonic extension. This map extends uniquely to a compact operator on real $L^2(0,L)$. On the unit ball of that space, the smallest worst-case $L^2$ error for recovering $T_hg$ from $N\ge0$ exact real continuous linear measurements of $g$ is

$$
 e_N(h)=\exp\!\left(-\frac{(N+1)\pi h}{L}\right).
$$

This holds even if each measurement is selected from the earlier answers and the deterministic reconstruction is nonlinear. The first $N$ sine coefficients attain the bound. It is also the least operator-norm error among linear approximants of rank at most $N$. Thus for $0<\varepsilon<1$ the least number of measurements for error at most $\varepsilon$ is

$$
 \max\!\left(0,\left\lceil \frac{L}{\pi h}\log(1/\varepsilon)\right\rceil-1\right).
$$

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the data and the observed trace use the same Lebesgue $L^2$ norm on the interval. For arbitrary $L^2$ data the trace map is defined by completion, not by requiring a bounded solution with pointwise values on the bottom edge.

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): rescale the interval basis to $e_j(x)=\sqrt{2/L}\sin(j\pi x/L)$, $j\ge1$. The height factor of the $j$th mode solves $Y^{\prime\prime}=(j\pi/L)^2Y$; boundedness and $Y(0)=1$ give $Y(y)=e^{-j\pi y/L}$. Each finite mode sum built this way is a bounded harmonic extension.
- [Weak maximum principle for harmonic functions](../../../potential-theory/maximum-principle-for-harmonic-functions/exists-mem-frontier-is-max-on-of-harmoni.md): for uniqueness in the class of bounded harmonic functions continuous up to the edges, let $v$ be a zero-data difference with $|v|\le M$. On a rectangle cut off at height $H$, both $v-My/H$ and $-v-My/H$ are nonpositive on its boundary, hence throughout. Letting $H\to\infty$ gives $v=0$. Thus on finite sums $T_he_j=s_je_j$ with $s_j=e^{-j\pi h/L}$. Parseval extends $T_h$ by continuity. Truncating after $N$ leaves a diagonal tail of norm $s_{N+1}$, attained on $e_{N+1}$.
- [Eckart–Young theorem in operator norm](../../eigenvalue-inequalities/eckart-young-best-rank-approx-operator-n.md): the truncations converge in norm to $T_h$. Their images of the unit ball have finite nets in their finite-dimensional ranges; using a truncation with tail norm below $\eta/2$ and an $\eta/2$-net shows that the full image is totally bounded. This proves compactness. The finite-dimensional best-rank bound already applies on $E=\operatorname{span}(e_1,\ldots,e_{N+1})$ after compressing a trial map to $E$; explicitly, the restriction of any rank-at-most-$N$ map to $E$ has a unit vector $v$ in its kernel, and on $E$, $\|T_hv\|_2\ge s_{N+1}\|v\|_2$. For adaptive measurements follow the answers obtained from the zero input. The at most $N$ linear functionals chosen along this path have a common unit null vector $v\in E$ by the same dimension count. Inductively $v$ and $-v$ give exactly those same zero answers, so both are assigned the same output $w$. The triangle inequality gives $2\|T_hv\|_2\le\|T_hv-w\|_2+\|-T_hv-w\|_2$; at least one error is $\ge s_{N+1}$. Reading the first $N$ coefficients and using the truncated extension supplies the matching upper bound. Solving $s_{N+1}\le\varepsilon$ yields the integer threshold.

## Related topics

- [Finite-rank approximation of compact operators](exists-finite-rank-approx.md): gives existence of finite-rank approximants in operator norm, without the trace map’s exact error or its information bound.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=225), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.2.1, Example 4.2.1, (4.2.3)–(4.2.4), printed p. 132, for the Dirichlet interval modes, and §6.2.3, (6.2.18)–(6.2.25), printed pp. 215–216, for the bounded half-strip solution and its decaying height factors. The optimal recovery error, the lower bound for adaptive measurements, and the measurement threshold are deductions here.
