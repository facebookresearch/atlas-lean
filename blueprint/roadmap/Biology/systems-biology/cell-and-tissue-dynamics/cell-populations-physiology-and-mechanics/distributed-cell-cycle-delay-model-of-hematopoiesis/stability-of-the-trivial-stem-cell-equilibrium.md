# Stability of the trivial stem-cell equilibrium

This page concerns the extinction state of a delay model of hematopoietic stem cells with distributed cell-cycle duration, where both cell populations are zero. It asks when this state attracts every solution and when it repels nearby ones.

**Model.** Hematopoietic stem cells are either resting ($G_0$ phase, total population $x(t)$) or proliferating ($y(t)$). Resting cells die at rate $\delta\ge0$ and enter the cycle at a density-dependent rate $\beta(x)$, where $\beta$ is positive, decreasing and tends to $0$ at infinity. Proliferating cells undergo apoptosis at rate $\gamma\ge0$. The cell-cycle duration $\tau$ is random with density $f$ supported on $[\underline\tau,\overline\tau]$, $0\le\underline\tau<\overline\tau$. At the end of the cycle each cell divides into two resting cells. Integrating the two age-structured transport equations over age gives, for $t\ge\overline\tau$,

$$\frac{dx}{dt}=-\big(\delta+\beta(x(t))\big)x(t)+2\int_{\underline\tau}^{\overline\tau}e^{-\gamma\tau}f(\tau)\,\beta(x(t-\tau))\,x(t-\tau)\,d\tau,$$

$$\frac{dy}{dt}=-\gamma y(t)+\beta(x(t))x(t)-\int_{\underline\tau}^{\overline\tau}e^{-\gamma\tau}f(\tau)\,\beta(x(t-\tau))\,x(t-\tau)\,d\tau .$$

The $x$-equation is closed. Here $y$ is determined by the history of $x$, and $y$ converges, or is periodic, whenever $x$ is. Write $K=\int_{\underline\tau}^{\overline\tau}e^{-\gamma\tau}f(\tau)\,d\tau$ for the probability of surviving one cycle. The trivial equilibrium is the constant solution $(0,0)$, with $x\equiv0$ and $y\equiv0$; it always exists and corresponds to extinction of the population.

**Theorem.** The equilibrium $(0,0)$ is globally asymptotically stable if $(2K-1)\beta(0)<\delta$, and unstable if $\delta<(2K-1)\beta(0)$.

## Expansion

Global stability of $0$ uses a Lyapunov functional on the history segment $\varphi=x_t$:

$$J(\varphi)=B(\varphi(\overline\tau))+\int_{\underline\tau}^{\overline\tau}e^{-\gamma\tau}f(\tau)\int_{\overline\tau-\tau}^{\overline\tau}\big(\beta(\varphi(\theta))\varphi(\theta)\big)^2\,d\theta\,d\tau,\qquad B(x)=\int_0^x\beta(s)s\,ds .$$

Its upper right derivative is bounded with the inequality $2ab\le a^2+b^2$ and is nonpositive under the stated condition. The LaSalle invariance principle then concludes.

## Depends on

None.

## Proof depends on

- [LaSalle's invariance principle](../../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)

## Sources

- M. Adimy, F. Crauste, S. Ruan, "A mathematical study of the hematopoiesis process with applications to chronic myelogenous leukemia", arXiv:0904.2493 (2009) <https://doi.org/10.48550/arXiv.0904.2493> — Theorem 3.1 (Section 3)
