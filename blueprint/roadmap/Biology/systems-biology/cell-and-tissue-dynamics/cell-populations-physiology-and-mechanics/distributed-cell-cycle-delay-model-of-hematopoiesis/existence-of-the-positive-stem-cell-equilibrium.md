# Existence of the positive stem-cell equilibrium

This page concerns the steady states with a positive resting population in a delay model of hematopoietic stem cells with distributed cell-cycle duration. It asks for which loss rates such a steady state exists, how many there are, and what fixes its level.

**Model.** Hematopoietic stem cells are either resting ($G_0$ phase, total population $x(t)$) or proliferating ($y(t)$). Resting cells die at rate $\delta\ge0$ and enter the cycle at a density-dependent rate $\beta(x)$, where $\beta$ is continuous, positive and strictly decreasing, and tends to $0$ at infinity. Proliferating cells undergo apoptosis at rate $\gamma\ge0$. The cell-cycle duration $\tau$ is random with density $f$ supported on $[\underline\tau,\overline\tau]$, $0\le\underline\tau<\overline\tau$. At the end of the cycle each cell divides into two resting cells. Integrating the two age-structured transport equations over age gives, for $t\ge\overline\tau$,

$$\frac{dx}{dt}=-\big(\delta+\beta(x(t))\big)x(t)+2\int_{\underline\tau}^{\overline\tau}e^{-\gamma\tau}f(\tau)\,\beta(x(t-\tau))\,x(t-\tau)\,d\tau,$$

$$\frac{dy}{dt}=-\gamma y(t)+\beta(x(t))x(t)-\int_{\underline\tau}^{\overline\tau}e^{-\gamma\tau}f(\tau)\,\beta(x(t-\tau))\,x(t-\tau)\,d\tau .$$

The $x$-equation is closed. Here $y$ is determined by the history of $x$. Write $K=\int_{\underline\tau}^{\overline\tau}e^{-\gamma\tau}f(\tau)\,d\tau$ for the probability of surviving one cycle. A positive equilibrium is a constant solution $E^*=(x^*,y^*)$ of the system with $x^*>0$. Its proliferating part is $y^*=\beta(x^*)x^*\int_{\underline\tau}^{\overline\tau}f(\tau)\frac{1-e^{-\gamma\tau}}{\gamma}\,d\tau$ if $\gamma>0$, and $y^*=\delta x^*\int_{\underline\tau}^{\overline\tau}\tau f(\tau)\,d\tau$ if $\gamma=0$.

**Proposition.** A unique positive equilibrium $E^*=(x^*,y^*)$ exists if and only if $0<\delta<(2K-1)\beta(0)$; then $\beta(x^*)=\delta/(2K-1)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Adimy, F. Crauste, S. Ruan, "A mathematical study of the hematopoiesis process with applications to chronic myelogenous leukemia", arXiv:0904.2493 (2009) <https://doi.org/10.48550/arXiv.0904.2493> — Section 3, existence of equilibria (stated before Theorem 3.1)
