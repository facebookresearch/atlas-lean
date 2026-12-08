# Divergence of resting cells at zero loss rate

This page concerns a delay model of hematopoietic stem cells with distributed cell-cycle duration, in the case where resting cells are never lost. It asks how the resting population behaves in the long run when it starts large.

**Model.** Hematopoietic stem cells are either resting ($G_0$ phase, total population $x(t)$) or proliferating ($y(t)$). Resting cells die at rate $\delta\ge0$ and enter the cycle at a density-dependent rate $\beta(x)$, where $\beta$ is positive, decreasing and tends to $0$ at infinity. Proliferating cells undergo apoptosis at rate $\gamma\ge0$. The cell-cycle duration $\tau$ is random with density $f$ supported on $[\underline\tau,\overline\tau]$, $0\le\underline\tau<\overline\tau$. At the end of the cycle each cell divides into two resting cells. Integrating the two age-structured transport equations over age gives, for $t\ge\overline\tau$,

$$\frac{dx}{dt}=-\big(\delta+\beta(x(t))\big)x(t)+2\int_{\underline\tau}^{\overline\tau}e^{-\gamma\tau}f(\tau)\,\beta(x(t-\tau))\,x(t-\tau)\,d\tau,$$

$$\frac{dy}{dt}=-\gamma y(t)+\beta(x(t))x(t)-\int_{\underline\tau}^{\overline\tau}e^{-\gamma\tau}f(\tau)\,\beta(x(t-\tau))\,x(t-\tau)\,d\tau .$$

The $x$-equation is closed. Write $K=\int_{\underline\tau}^{\overline\tau}e^{-\gamma\tau}f(\tau)\,d\tau$ for the probability of surviving one cycle. The function $x\beta(x)$ is eventually decreasing when there is $\overline x\ge0$ such that $x\mapsto x\beta(x)$ is decreasing for $x\ge\overline x$. The initial value is the initial resting population $x(0)$, and it is large enough when $x(0)\ge\overline x$.

**Proposition.** If $\delta=0$, $K>\frac12$, $x\beta(x)$ is eventually decreasing and the initial value is large enough, then $x(t)\to+\infty$.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Adimy, F. Crauste, S. Ruan, "A mathematical study of the hematopoiesis process with applications to chronic myelogenous leukemia", arXiv:0904.2493 (2009) <https://doi.org/10.48550/arXiv.0904.2493> — Proposition 2.2 (Section 2)
