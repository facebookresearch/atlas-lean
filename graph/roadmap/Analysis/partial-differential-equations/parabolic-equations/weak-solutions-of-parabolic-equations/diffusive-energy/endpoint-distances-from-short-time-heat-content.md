# Endpoint distances from short-time heat content

Let $E$ be the union of $m\ge1$ bounded intervals of positive length on the real line, with a positive gap between successive intervals. Write $L=|E|$. Let $u$ solve the free line heat equation with known diffusivity $\kappa>0$ and initial temperature $\mathbf1_E$ by Gaussian convolution. Observe the heat still inside the original set,

$$
 H(t)=\int_E u(t,x)\,dx.
$$

There is no absorbing boundary: heat may leave and return. List the endpoints as $e_1<\cdots<e_{2m}$, with $\sigma_i=+1$ at left endpoints and $-1$ at right endpoints. At each positive distance $d$ define its signed multiplicity

$$
 c_d=\sum_{i<j:\ e_j-e_i=d}\sigma_i\sigma_j.
$$

Exact values of $H(t_j)$ at **any** positive sequence $t_j\to0$ determine $L,m$ and all nonzero $c_d$, and hence the entire curve and the spatial overlap function $r\mapsto |E\cap(E-r)|$. What is determined at a distance is the net count, not the individual pairs. Even the entire curve need not determine $E$ up to translation and reflection.

For explicit recovery put $s=\kappa t$ and $K_d(s)=2\int_d^\infty(r-d)(4\pi s)^{-1/2}e^{-r^2/(4s)}\,dr$. The exact expansion and its individual small-time scales are

$$
 H(t)=L-2m\sqrt{s/\pi}-\sum_{d>0}c_d K_d(s),\qquad
 K_d(s)=\frac{4s^{3/2}}{\sqrt\pi\,d^2}e^{-d^2/(4s)}\big(1+O(s/d^2)\big).
$$

The sum is finite. With $s_j=\kappa t_j$, take $L=\lim_j H(t_j)$ and $m=\lim_j (L-H(t_j))/(2\sqrt{s_j/\pi})$. Start the residual at $R_j=L-2m\sqrt{s_j/\pi}-H(t_j)$. If it is not eventually zero, its least remaining visible distance and signed count are

$$
 d=\sqrt{\lim_j -4s_j\log|R_j|},\qquad c_d=\lim_j R_j/K_d(s_j).
$$

Subtract $c_d K_d(s_j)$ and repeat until the residual is zero. These are limits from exact data, not a stability guarantee for noisy measurements.

## Depends on

- [Fundamental solution of the heat equation](../../heat-equation/heat-kernel.md): write $G_s(r)=(4\pi s)^{-1/2}e^{-r^2/(4s)}$ for the even, mass-one heat kernel with elapsed diffusion parameter $s$.
- [The heat solution at positive times](../../heat-equation/heat-kernel-initial-value-construction-in-one-di/heat-solution-of-pos.md): at positive times the full-line solution used here is $u(t,x)=\int_E G_{\kappa t}(x-y)\,dy$. Changing any endpoint convention does not change these integrals.

## Proof depends on

- [Tonelli's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): Tonelli and translation of the difference variable give $H(t)=\int_{\mathbb R}G_s(r)w(r)\,dr$, with $w(r)=\int\mathbf1_E(x)\mathbf1_E(x+r)\,dx$. This is an even, continuous, compactly supported piecewise linear function: it is a finite sum of intersection lengths of two intervals, one translated. It has $w(0)=L$ and right derivative $-m$ at zero, since each interval overlaps only itself for positive shifts smaller than all lengths and gaps.

At any $r>0$ not a difference of endpoints, $w'(r)=\sum_j\sigma_j\mathbf1_E(e_j-r)$. Indeed in the integrals of $\mathbf1_E$ over translated intervals $[e_{2k-1}-r,e_{2k}-r]$ the moving lower limit contributes positively and the upper limit negatively. As $r$ increases through $d$, each term with $e_j-e_i=d$ crosses $e_i$ in the decreasing direction, giving a jump $-\sigma_j\sigma_i$ in the slope. Summing simultaneous crossings gives the identity

$$
 w(r)=L-mr-\sum_{d>0}c_d(r-d)_+\qquad(r\ge0).
$$

Since $w$ vanishes identically for large $r$, comparison of its final slope and intercept gives $m=-\sum_dc_d$ and $L=-\sum_d d\,c_d$. In particular, the signed distance counts already determine the overlap function. Conversely its initial value and slope and its subsequent slope changes recover $L,m,c_d$.
- [Tail integral form of the complementary error function](../../heat-equation/fick-diffusion/erfc-tail.md): integrating the piecewise linear formula against the even Gaussian gives the exact expansion, since $2\int_0^\infty rG_s(r)dr=2\sqrt{s/\pi}$. Each scale can also be evaluated as $K_d(s)=2\sqrt{s/\pi}\,e^{-d^2/(4s)}-d\,\operatorname{erfc}(d/(2\sqrt s))$. To extract the small difference without subtracting its two nearly equal terms, put $r=d+(2s/d)v$ in the defining integral. After taking out the stated prefactor the remaining integral is $\int_0^\infty v e^{-v}e^{-sv^2/d^2}\,dv$. It differs from $1$ in absolute value by at most $(s/d^2)\int_0^\infty v^3e^{-v}dv=6s/d^2$, by $0\le1-e^{-y}\le y$. This proves the claimed uniform remainder bound.
- [Dominated convergence theorem along a countably generated filter](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): in particular the rescaled integral tends to one along any $s_j\to0$ (also by domination by $ve^{-v}$). Every positive-distance scale is smaller than any positive power of $s$, giving the first two limits. In a nonempty residual sum let $d$ be its smallest distance with nonzero coefficient. For each remaining $d'>d$ the ratio $K_{d'}(s)/K_d(s)$ tends to zero exponentially by the explicit prefactors. Hence $R_j/K_d(s_j)\to c_d\ne0$; the residual has a fixed nonzero sign eventually. Since $s_j\log s_j\to0$, the scaled logarithm in the recovery formula tends to $d^2$. Subtracting the **exact** recovered term, not just its asymptotic equivalent, leaves precisely the sum over the larger distances. There are at most $\binom{2m}{2}$ distinct distances, so the process ends. An eventually zero residual cannot conceal a nonempty tail by the same leading-term argument.

Cancellation is possible: for endpoints $0,1,2,4$, the pairs $(0,2)$ and $(2,4)$ have opposite sign products. Thus $c_2=0$ although two pairs occur at that distance. This causes no slope change and no term at that scale.
- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): for a noncongruent example, take the sets of left endpoints $X=\{0,1,4,10,12,17\}$ and $Y=\{0,1,8,11,13,17\}$. For each set form the union of intervals of common length $1/4$ starting at those points. In either list the fifteen positive pair distances, counted with multiplicity, are precisely $1,2,\ldots,13,16,17$. Their ordered difference multisets therefore agree, including six copies of zero. Expanding the overlap integral into the finite double sum for the component intervals shows that it is the sum, over ordered left-endpoint differences $v$, of $(1/4-|r-v|)_+$. Both unions thus have the same overlap function and the same heat content for all $t>0$. A translation between the normalized unions would have to be zero; a reflection between them would send their left endpoints to $17-X=\{0,5,7,13,16,17\}$, not to $Y$. The equal data therefore do not imply congruence.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=116), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.1, (3.2.2)–(3.2.3), printed p. 106, for the full-line heat convolution and Gaussian kernel. The overlap formula, recovery of signed endpoint distances from arbitrary short-time samples, cancellations, and the noncongruent equal-data example are deductions here.
