# Periodic heating and low-frequency moment thresholds

Consider $u_t=\kappa\Delta u+F$ on $\mathbb R^d$, $d\ge1$, with $\kappa>0$ and initial state $u_0\in L^2(\mathbb R^d)$. Assume $F$ is $P$-periodic in time with $P>0$ and $F\in L^2((0,P);L^2(\mathbb R^d))$. Its time mean $g=P^{-1}\int_0^P F(s)\,ds$ is assumed smooth and compactly supported in space; the oscillatory part need not be. Solutions and periodicity are understood in $C_tL^2_x$ in the mild sense. Use the unitary spatial Fourier transform with exponential $e^{-ix\cdot\xi}$ and factor $(2\pi)^{-d/2}$.

If $g=0$, there is a unique periodic response and it attracts every initial state in $L^2$. Otherwise let $m$ be the least total order of a nonzero spatial moment of $g$, and define the nonzero homogeneous polynomial and its angular weight by

$$
 p_m(\eta)=\frac{(2\pi)^{-d/2}(-i)^m}{m!}\int_{\mathbb R^d}(x\cdot\eta)^m g(x)\,dx,\qquad B=\int_{\mathbb S^{d-1}} |p_m(\theta)|^2\,d\sigma(\theta).
$$

Here $d\sigma$ is ordinary surface measure (counting measure on $\{-1,1\}$ when $d=1$). Set $\beta=d+2m$. A periodic $L^2$ response exists **if and only if $\beta>4$**. It is unique when it exists and attracts every mild solution in $L^2$. Thus in dimensions one and two both mass and first moments of $g$ must vanish; in dimensions three and four only mass must vanish; in dimensions at least five no cancellation is required. When $\beta\le4$, every solution is unbounded in $L^2$, regardless of $u_0$.

**Below threshold, $\beta<4$.** Put $K(\eta)=p_m(\eta)(1-e^{-|\eta|^2})/|\eta|^2$, taking the scalar factor as one at zero. There is an $L^2(d\eta)$ profile and an exact squared-norm asymptotic:

$$
 \frac{(\kappa t)^{m/2}}{t}\,\widehat u\!\left(t,\frac{\eta}{\sqrt{\kappa t}}\right)\longrightarrow K(\eta),\qquad
 \|u(t)\|_2^2\sim\frac{(\kappa t)^{(4-\beta)/2}}{\kappa^2}\, B\int_0^\infty(1-e^{-s^2})^2 s^{\beta-5}\,ds.
$$

**At threshold, $\beta=4$.** One has $\|u(t)\|_2^2\sim B\log(\kappa t)/(2\kappa^2)$. The growth is spread across logarithmic frequency scales rather than one rescaled band. More precisely, fix the reference frequency radius to be one and write $L_t=\log\sqrt{\kappa t}>0$ for large $t$. Push the spectral energy probability $|\widehat u(t,\xi)|^2\,d\xi/\|u(t)\|_2^2$ forward by

$$\xi\longmapsto \left(-\frac{\log|\xi|}{L_t},\frac{\xi}{|\xi|}\right),\qquad \xi\ne0.$$

The result converges in total variation on $\mathbb R\times\mathbb S^{d-1}$ to the product of uniform probability on $[0,1]$ and $|p_m(\theta)|^2\,d\sigma(\theta)/B$. The measure at $\xi=0$ is zero. Both limiting laws apply to complex as well as real forcing and involve only its time mean.

## Depends on

- [Heat Duhamel](heat-duhamel.md): use the whole-space version of the Duhamel term: $u(t)=S(t)u_0+\int_0^t S(t-s)F(s)\,ds$, with $S(t)$ the heat semigroup of diffusivity $\kappa$. The integral here is in $L^2_x$; no pointwise value of the given forcing is required.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the spatial norm and spectral energy use ordinary Lebesgue measure. In time use $dt/P$ on one period for Fourier coefficients. Periodicity of the forcing is up to equality almost everywhere, whereas the resulting mild solution has continuous $L^2$ time slices.
- [Total variation distance between finite measures](../../../Probability/convergence-of-measures/total-variation-distance/total-variation-dist.md): the critical frequency law concerns probability measures: total variation distance is the supremum of the absolute mass difference over measurable sets. Passing to the image under the frequency map cannot enlarge this distance, since each image event is tested by its measurable preimage.

## Proof depends on

- [Plancherel inner-product identity on $L^2$](../../harmonic-analysis/time-frequency-representations/plancherel-inner-product-identity.md): for a smooth compactly supported space test, integration by parts in each coordinate sends $\Delta$ to $-|\xi|^2$. Solving the scalar homogeneous time equation gives the multiplier $e^{-\kappa t|\xi|^2}$ for $S(t)$. It extends by Plancherel to a contraction on $L^2_x$; the angular and $2\pi$ Fourier conventions correspond by rescaling frequency. Its strong continuity follows by dominated convergence of multipliers. The mild formula therefore makes sense for $L^1$-in-time forcing on every finite interval, in particular here: temporal Cauchy–Schwarz gives that local integrability. Translation in $t$ in the formula, the semigroup law and dominated convergence give continuity of the integral term; the contribution of a shrinking time interval tends to zero by absolute continuity of its norm integral.
- [Parseval's identity on the circle](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md): write $\omega=2\pi/P$ and $F_k=P^{-1}\int_0^P F(s)e^{-ik\omega s}\,ds$, so $F_0=g$. Time Parseval gives $\sum_k\|F_k\|_2^2=P^{-1}\int_0^P\|F(s)\|_2^2ds$: apply scalar Parseval on a temporal period to the coordinates in a countable orthonormal basis of $L^2_x$, then sum the nonnegative terms. For $k\ne0$ define $V_k$ by $\widehat V_k(\xi)=\widehat F_k(\xi)/(ik\omega+\kappa|\xi|^2)$. Then $\|V_k\|_2\le\|F_k\|_2/(|k|\omega)$. Cauchy–Schwarz and $\sum_{k\ne0}k^{-2}<\infty$ show that $V(t)=\sum_{k\ne0}e^{ik\omega t}V_k$ converges uniformly in $L^2_x$ for all time. It defines a bounded continuous $P$-periodic function.
- [Fourier series of a square-integrable function converge in L²](../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md): the temporal Fourier partial sums of $F-g$ converge in $L^2_t L^2_x$ on a period, by the scalar basis expansion and the Parseval tail just computed. For a finite sum, $e^{ik\omega t}V_k$ is a particular solution: the scalar multiplier identity follows by integrating $e^{-\kappa(t-s)|\xi|^2}e^{ik\omega s}$ from $0$ to $t$. Passing to the limit in its mild formula is justified since on a fixed finite time interval the forcing tails tend to zero in $L^1_t L^2_x$, and $S$ is contractive. Thus the entire nonzero-time-frequency response is $V(t)-S(t)V(0)$ for zero initial data. For general $u_0$, the exact decomposition in space Fourier variables is

$$
 \widehat u(t,\xi)=D_t(\xi)+\widehat V(t,\xi)+e^{-\kappa t|\xi|^2}(\widehat u_0-\widehat V(0))(\xi),\qquad
 D_t(\xi)=\frac{1-e^{-\kappa t|\xi|^2}}{\kappa|\xi|^2}\widehat g(\xi).
$$

At zero frequency the quotient in $D_t$ is interpreted as $t$. Apart from $D_t$ the entire right side has bounded $L^2$ norm uniformly in $t\ge0$, including all initial-state dependence.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): compact support gives a convergent Taylor expansion of $\widehat g$ at the origin, by expanding the exponential under the integral with a uniform exponential majorant on bounded frequency sets. In fact the expansion converges at every frequency. If all moments vanished, $\widehat g=0$ and hence $g=0$. Otherwise its first term is $p_m$ by the multinomial formula, and uniformly in direction $\widehat g(r\theta)=r^m p_m(\theta)+O_g(r^{m+1})$ for $0\le r\le1$; a remainder bound follows by integrating the Taylor remainder of the exponential on the fixed spatial support. The nonzero polynomial gives $B>0$. The condition $\widehat g/(\kappa |\xi|^2)\in L^2$ is therefore exactly $\beta>4$: the squared angular integral of $r^{-m}\widehat g(r\theta)$ tends to $B$, and the remaining radial integral near zero is comparable to $\int_0^1 r^{\beta-5}dr$. At infinity $\widehat g\in L^2$ suffices.

When this condition holds let $W$ have transform $\widehat g/(\kappa|\xi|^2)$; use $W=0$ for $g=0$. Then $D_t=\widehat W-\widehat{S(t)W}$. The periodic solution is $W+V(t)$ and the difference from it for any initial state equals $S(t)(u_0-W-V(0))$. For any $h\in L^2$, $\|S(t)h\|_2\to0$ by dominated convergence, since $e^{-\kappa t|\xi|^2}\to0$ for almost every $\xi$. A periodic homogeneous difference must therefore be zero (evaluate it at times separated by full periods). This proves uniqueness and attraction. For the converse it remains to quantify the growth when $\beta\le4$.

For $\beta<4$ substitute $\xi=\eta/\sqrt{\kappa t}$ in the mean term and multiply by $(\kappa t)^{m/2}/t$. Its limit is $K$ pointwise by the Taylor expansion. Globally $|\widehat g(\xi)|\le C_g|\xi|^m$, using the local bound and the bounded transform of the integrable source for $|\xi|\ge1$. The scaled term is thus bounded by $C_g |\eta|^m\min(1,|\eta|^{-2})$. This is square integrable both at zero and at infinity exactly as needed here: the two radial powers after squaring are $\beta-1$ and $\beta-5$. Dominated convergence gives convergence in $L^2(d\eta)$. For a spatial Fourier remainder bounded in $L^2(d\xi)$ the same rescaling multiplies its norm by $(\kappa t)^{\beta/4}/t$, which tends to zero. The profile consequently holds for the full solution. Squaring the norm and undoing the rescaling gives the positive leading constant in the statement by polar integration. In particular every solution grows unboundedly in this regime.
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): at $\beta=4$ compare the dominant Fourier term with the explicit annular field

$$H_t(r\theta)=\kappa^{-1} r^{m-2}p_m(\theta)\,\mathbf1_{\{e^{-L_t}<r<1\}}.$$

The difference $\widehat u(t)-H_t$ is bounded in $L^2$ independently of $t$ for $\kappa t>1$. Indeed, besides the already bounded terms, $D_t$ on $r\ge1$ costs at most $\|g\|_2/\kappa$. On $r<1$ replacing $\widehat g$ by its first Taylor term costs in squared norm at most a constant times $\int_0^1r^{\beta-3}\,dr$, finite. Finally replacing $1-e^{-\kappa tr^2}$ by the sharp indicator there costs in squared norm at most

$$\frac{B}{\kappa^2}\int_0^\infty\left|1-e^{-s^2}-\mathbf1_{\{s>1\}}\right|^2\frac{ds}{s}<\infty,$$

by $s=\sqrt{\kappa t}\,r$ and the critical radial power $r^{-1}$. At zero the integrand is $O(s^3)$ and at infinity it decays exponentially. These bounds depend only on the fixed data, not on time. Direct integration gives $\|H_t\|_2^2=B L_t/\kappa^2$, proving the critical norm asymptotic and unboundedness. This finishes necessity of the periodic-response criterion.

For the frequency law, $\||v|^2-|w|^2\|_1\le\|v-w\|_2(\|v\|_2+\|w\|_2)$. Hence the squared densities of $\widehat u(t)$ and $H_t$, each normalized by its own squared norm, differ by a quantity tending to zero in $L^1$, by the bounded error and the divergence of $\|H_t\|_2$. Pushforward cannot increase total variation. In polar coordinates the probability of the template is exactly $(dr/(rL_t))\,|p_m(\theta)|^2d\sigma/B$ on $e^{-L_t}<r<1$. Changing variables $y=-\log r/L_t$ gives the claimed product measure at every such time for the template, and therefore the total-variation limit for the actual solution.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=114), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.1.3, (3.1.19)–(3.1.20), printed pp. 104–105, for the forced heat formula on the line. Justifying the line Duhamel contribution is posed as an exercise in Exercise 3.1.1, printed p. 105. The line heat multiplier is (5.3.3)–(5.3.5), §5.3.1, printed p. 198. For the unitary Fourier convention see Theorem 5.2.2(iii), printed pp. 184–185, and Definition 5.2.A.1, printed p. 189. Proving the adjoint/inverse Fourier identities is posed as an exercise in Problem 1(a), printed p. 195; proving their multidimensional counterparts is posed as an exercise in Problem 7(a), printed p. 197. The multidimensional reduction, periodic-response criterion, attracting solution, subcritical profile and critical logarithmic frequency law are deductions here.
