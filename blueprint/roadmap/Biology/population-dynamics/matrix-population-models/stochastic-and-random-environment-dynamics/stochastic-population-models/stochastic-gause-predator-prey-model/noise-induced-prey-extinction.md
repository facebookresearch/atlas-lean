# Noise-induced prey extinction

This page is about the effect of strong environmental noise on the prey in the stochastic Gause predator–prey model. It gives a noise level on the prey that settles the prey's long-run fate, whatever the predator parameters are.

In nondimensional form, consider prey $x$ with logistic growth, predators $y$, and independent multiplicative white noise:

$$
dx=\big(x(1-x)-\varphi(x)y\big)\,dt+\sigma_xx\,dB_x,\qquad dy=\big(\beta\varphi(x)y-\delta y\big)\,dt+\sigma_yy\,dB_y.
$$

Here $x=x(t)$ and $y=y(t)$ at time $t\ge0$ are the solution started from an initial value in the open positive quadrant $\{(x,y):x>0,\ y>0\}$, and $B_x,B_y$ are independent standard Brownian motions. The constant $\beta>0$ is the predator's interaction coefficient, $\delta>0$ its mortality rate, and $\sigma_x,\sigma_y>0$ are the noise intensities. The functional response $\varphi$ is continuous and nonnegative with $\varphi(0)=0$ and $\sup_{x>0}\varphi(x)/x\le1$ (sub-linear).

Let $\mathcal E_x=[\lim_{t\to\infty}x(t)=0]$ be the event that the prey goes extinct eventually, that is, $x(t)\to0$ as $t\to\infty$. The symbol $\mathbb P$ denotes probability.

**Theorem.** If $\sigma_x^2>2$, then $\mathbb P(\mathcal E_x)=1$.

## Proof sketch

By Itô's formula, $d\log x=(1-x-\varphi(x)y/x-\sigma_x^2/2)\,dt+\sigma_x\,dB_x$. Since the drift is at most $1-\sigma_x^2/2$, the strong law for Brownian motion gives $\limsup t^{-1}\log x\le1-\sigma_x^2/2<0$.

## Sources

- Andrés Sanchéz, Leon A. Valencia and Jorge M. Ramirez Osorio, "The Stochastic Gause Predator-Prey model: Noise-induced extinctions and invariance", *Mathematical Biosciences and Engineering* 22 (2025), 1999–2019, <https://doi.org/10.3934/mbe.2025073>. Preprint version: arXiv:2409.05237 (2024), Theorem 4, <https://doi.org/10.48550/arXiv.2409.05237>.
