# Which initial heat modes can one interior thermometer detect?

Let $L,\kappa>0$, let $f\in L^2(0,L;\mathbb R)$ be the initial temperature, and let $u$ be its Dirichlet heat evolution with diffusivity $\kappa$ and both endpoints held at zero. Fix $0<\alpha<1$. A thermometer gives the exact values $y_j=u(\alpha L,t_j)$ at any sequence of positive times $t_j\to\infty$. Write $e_n(x)=\sqrt{2/L}\sin(n\pi x/L)$, $f_n=\langle e_n,f\rangle$, $c=\kappa\pi^2/L^2$, and $b_n=e_n(\alpha L)f_n$ for $n\ge1$.

The samples determine each $b_m$ successively by

$$
 b_m=\lim_{j\to\infty}e^{cm^2t_j}\left(y_j-\sum_{n=1}^{m-1} b_ne^{-cn^2t_j}\right).
$$

If $\alpha$ is irrational they determine $f$ uniquely. If $\alpha=p/q$ in lowest terms, the kernel of the observation map is exactly the closed span of $e_q,e_{2q},\ldots$: every other coefficient is recoverable. In either case, even on the closed span of the visible modes, there is no constant bounding the input $L^2$ norm by the supremum of the temperature readings over all $t\ge t_0$, for any fixed delay $t_0>0$.

## Depends on

- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): $f$ is specified only as a Lebesgue class. No point value of the initial temperature is used; the sensor evaluates the positive-time solution.

## Proof depends on

- [The sine Hilbert basis of $L^2([0, 1])$](../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): rescaling the sine basis to $(0,L)$ gives $\sum |f_n|^2=\|f\|_2^2$. The separated series is $u(x,t)=\sum_{n\ge1} f_ne_n(x)e^{-cn^2t}$. For $t\ge t_0>0$ it converges absolutely and uniformly in $x,t$ by Cauchy–Schwarz, since $|e_n|\le\sqrt{2/L}$ and $\sum e^{-2cn^2t_0}<\infty$. The same estimate with any fixed power of $n$ allows termwise differentiation for $t>0$; the series has zero endpoint values and converges to $f$ in $L^2$ as $t\downarrow0$ by dominated convergence of the squared coefficient errors. Thus its values at the thermometer are well defined and use only $f$ as an $L^2$ class.
- [Single-mode solution of the Dirichlet heat equation](../../partial-differential-equations/heat-equation/single-mode-solution-of-the-dirichlet-heat-equation.md): each $n$th sine mode obeys the same single-mode calculation with frequency $n\pi/L$: differentiating in $t$ or twice in $x$ supplies the matching factors $-cn^2$ or $-(n\pi/L)^2$. After removing the first $m-1$ sensor coefficients and multiplying by $e^{cm^2t}$, the error relative to $b_m$ is $\sum_{n>m} b_ne^{-c(n^2-m^2)t}$. For $t\ge t_0$ its absolute value is at most $\sqrt{2/L}\,\|f\|_2 e^{-c(2m+1)t}/\sqrt{1-e^{-2ct_0}}$, uniformly in $m\ge1$: factor out the exponential for $n=m+1$, apply Cauchy–Schwarz, and use $(m+1+\ell)^2-(m+1)^2\ge\ell$ for $\ell\ge0$. The remainder tends to zero along the given times, proving the recursion by induction even when preceding coefficients vanish. Dividing by $e_m(\alpha L)$ recovers exactly the visible modes. Its zeros occur precisely when $m\alpha$ is an integer; the sine basis then gives both directions of the kernel claim. Finally take unit inputs $e_m$ along any visible indices tending to infinity (all indices for irrational $\alpha$, for example $m=1+jq$ for rational $\alpha$). Their supremal observation for $t\ge t_0$ is at most $\sqrt{2/L}\,e^{-cm^2t_0}\to0$, precluding a bounded inverse even on those modes.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=219), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.1.1, (6.1.1)–(6.1.3), printed p. 209, for the Dirichlet heat problem, and (6.1.5)–(6.1.9), printed pp. 209–210, for the decaying modes and the initial sine coefficients. The recovery recursion, its uniform tail bound, the rational-position obstruction, and the delayed instability are deductions here from that series.
