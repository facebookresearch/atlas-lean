# Hopf bifurcation of the positive equilibrium

This page concerns the positive steady state of a delay model of hematopoietic stem cells with distributed cell-cycle duration, when the slope of the cycle-entry flux there is strongly negative. It asks how the steady state loses stability as that slope decreases, and which solutions then appear.

**Model.** Hematopoietic stem cells are either resting ($G_0$ phase, total population $x(t)$) or proliferating ($y(t)$). Resting cells die at rate $\delta\ge0$ and enter the cycle at a density-dependent rate $\beta(x)$, where $\beta$ is positive, decreasing and tends to $0$ at infinity. Proliferating cells undergo apoptosis at rate $\gamma\ge0$. The cell-cycle duration $\tau$ is random with density $f$ supported on $[\underline\tau,\overline\tau]$, $0\le\underline\tau<\overline\tau$. At the end of the cycle each cell divides into two resting cells. Integrating the two age-structured transport equations over age gives, for $t\ge\overline\tau$,

$$\frac{dx}{dt}=-\big(\delta+\beta(x(t))\big)x(t)+2\int_{\underline\tau}^{\overline\tau}e^{-\gamma\tau}f(\tau)\,\beta(x(t-\tau))\,x(t-\tau)\,d\tau,$$

$$\frac{dy}{dt}=-\gamma y(t)+\beta(x(t))x(t)-\int_{\underline\tau}^{\overline\tau}e^{-\gamma\tau}f(\tau)\,\beta(x(t-\tau))\,x(t-\tau)\,d\tau .$$

The $x$-equation is closed. Here $y$ is determined by the history of $x$, and $y$ converges, or is periodic, whenever $x$ is. Write $K=\int_{\underline\tau}^{\overline\tau}e^{-\gamma\tau}f(\tau)\,d\tau$ for the probability of surviving one cycle.

The existence condition is $0<\delta<(2K-1)\beta(0)$. Under it, the positive equilibrium $E^*=(x^*,y^*)$ is the constant solution with $x^*>0$ and $\beta(x^*)=\delta/(2K-1)$. Let $\beta^*=\frac{d}{dx}\big(x\beta(x)\big)\big|_{x^*}$ and $\widetilde\delta=-\delta/(2K+1)$. The slope $\beta^*$ is used as the bifurcation parameter, with $\delta$, $\gamma$ and $f$ held fixed. Linearizing the $x$-equation at $x^*$ gives the characteristic equation, in the complex variable $\lambda$,

$$\lambda+\delta+\beta^*-2\beta^*\int_{\underline\tau}^{\overline\tau}e^{-(\lambda+\gamma)\tau}f(\tau)\,d\tau=0.$$

A root is simple when it has multiplicity one. A pair of roots $\pm i\omega_c$ crosses transversally at $\beta^*=\beta^*_c$ when the derivative of the real part of the root branch through $i\omega_c$ with respect to $\beta^*$ is nonzero there. Let $C(\omega)=\int_{\underline\tau}^{\overline\tau}e^{-\gamma\tau}f(\tau)\cos(\omega\tau)\,d\tau$ and $S(\omega)=\int_{\underline\tau}^{\overline\tau}e^{-\gamma\tau}f(\tau)\sin(\omega\tau)\,d\tau$ be the cosine and sine transforms of $e^{-\gamma\tau}f(\tau)$, and let $g(\omega)=\omega(1-2C(\omega))/(2S(\omega))$ for $\omega>0$. The finite exceptional set is the set of critical values of $g$, that is, the values $g(\omega)$ at points $\omega$ where $g'(\omega)=0$.

**Theorem.** Suppose $\underline\tau=0$, so that the cycle length can be arbitrarily short, and $\tau\mapsto e^{-\gamma\tau}f(\tau)$ is decreasing. Then for every $\delta$ satisfying the existence condition, except a finite exceptional set, there is $\beta^*_c<\widetilde\delta$ with the following property. $E^*$ is locally asymptotically stable for $\beta^*_c<\beta^*\le\widetilde\delta$, and a Hopf bifurcation occurs at $\beta^*=\beta^*_c$. There the characteristic equation has a pair of simple roots $\pm i\omega_c$, with $\omega_c>0$, crossing transversally, so periodic solutions branch off.

The oscillations are proposed as a mechanism for periodic chronic myelogenous leukemia, in which blood counts oscillate with periods longer than the cell cycle.

## Expansion

Purely imaginary roots $i\omega$ must satisfy $\delta=g(\omega)$. When $e^{-\gamma\tau}f$ is decreasing, an induction over the half-periods $\omega\overline\tau\in(k\pi,(k+1)\pi]$ shows $S(\omega)>0$ for all $\omega>0$. This yields a solution $(\beta^*_c,\omega_c)$ and the transversality sign $-C'(\omega_c)-\delta(S/\omega)'(\omega_c)\neq0$ off the finite set of critical values of $g$. Destabilization therefore needs $\beta^*$ sufficiently negative, that is, a steep decrease of the cycle-entry rate near $x^*$.

## Depends on

- [Existence of the positive stem-cell equilibrium](existence-of-the-positive-stem-cell-equilibrium.md)

## Proof depends on

- [Local stability of the positive equilibrium](local-stability-of-the-positive-equilibrium.md)
- [Boundedness of the stem-cell model](boundedness-of-the-stem-cell-model.md)

## Sources

- M. Adimy, F. Crauste, S. Ruan, "A mathematical study of the hematopoiesis process with applications to chronic myelogenous leukemia", arXiv:0904.2493 (2009) <https://doi.org/10.48550/arXiv.0904.2493> — Lemma 4.1 and Theorem 4.1 (Section 4)
