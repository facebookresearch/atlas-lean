# Local stability of the positive equilibrium

This page concerns the positive steady state of a delay model of hematopoietic stem cells with distributed cell-cycle duration. It asks for a condition on the slope of the cycle-entry flux at that state under which small perturbations die out, whatever the cycle-length distribution.

**Model.** Hematopoietic stem cells are either resting ($G_0$ phase, total population $x(t)$) or proliferating ($y(t)$). Resting cells die at rate $\delta\ge0$ and enter the cycle at a density-dependent rate $\beta(x)$, where $\beta$ is positive, decreasing and tends to $0$ at infinity. Proliferating cells undergo apoptosis at rate $\gamma\ge0$. The cell-cycle duration $\tau$ is random with density $f$ supported on $[\underline\tau,\overline\tau]$, $0\le\underline\tau<\overline\tau$. At the end of the cycle each cell divides into two resting cells. Integrating the two age-structured transport equations over age gives, for $t\ge\overline\tau$,

$$\frac{dx}{dt}=-\big(\delta+\beta(x(t))\big)x(t)+2\int_{\underline\tau}^{\overline\tau}e^{-\gamma\tau}f(\tau)\,\beta(x(t-\tau))\,x(t-\tau)\,d\tau,$$

$$\frac{dy}{dt}=-\gamma y(t)+\beta(x(t))x(t)-\int_{\underline\tau}^{\overline\tau}e^{-\gamma\tau}f(\tau)\,\beta(x(t-\tau))\,x(t-\tau)\,d\tau .$$

The $x$-equation is closed. Here $y$ is determined by the history of $x$, and $y$ converges whenever $x$ does. Write $K=\int_{\underline\tau}^{\overline\tau}e^{-\gamma\tau}f(\tau)\,d\tau$ for the probability of surviving one cycle. When $0<\delta<(2K-1)\beta(0)$, the positive equilibrium $E^*=(x^*,y^*)$ is the constant solution with $x^*>0$ and $\beta(x^*)=\delta/(2K-1)$. Let $\beta^*=\frac{d}{dx}\big(x\beta(x)\big)\big|_{x^*}$ and $\widetilde\delta=-\delta/(2K+1)$.

**Theorem.** Assume $0<\delta<(2K-1)\beta(0)$. If $\beta^*\ge\widetilde\delta$, then $E^*$ is locally asymptotically stable for all delay distributions.

## Expansion

For $E^*$, with $u=x-x^*$, the linearization $\dot u=-(\delta+\beta^*)u+2\beta^*\int e^{-\gamma\tau}f(\tau)u(t-\tau)\,d\tau$ gives the characteristic equation

$$\lambda+\delta+\beta^*-2\beta^*\int_{\underline\tau}^{\overline\tau}e^{-(\lambda+\gamma)\tau}f(\tau)\,d\tau=0.$$

## Depends on

- [Existence of the positive stem-cell equilibrium](existence-of-the-positive-stem-cell-equilibrium.md)

## Proof depends on

- [Existence of the positive stem-cell equilibrium](existence-of-the-positive-stem-cell-equilibrium.md)

## Sources

- M. Adimy, F. Crauste, S. Ruan, "A mathematical study of the hematopoiesis process with applications to chronic myelogenous leukemia", arXiv:0904.2493 (2009) <https://doi.org/10.48550/arXiv.0904.2493> — Theorem 3.2 (Section 3)
