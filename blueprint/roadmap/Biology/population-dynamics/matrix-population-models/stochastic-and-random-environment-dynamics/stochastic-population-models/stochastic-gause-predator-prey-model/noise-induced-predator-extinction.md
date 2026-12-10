# Noise-induced predator extinction

This page is about the effect of noise on the predator in the stochastic Gause predator–prey model with a bounded functional response. It gives a condition on the predator's noise intensity and on the parameters $\beta$ and $\delta$ that settles the predator's long-run fate.

In nondimensional form, consider prey $x$ with logistic growth, predators $y$, and independent multiplicative white noise:

$$
dx=\big(x(1-x)-\varphi(x)y\big)\,dt+\sigma_xx\,dB_x,\qquad dy=\big(\beta\varphi(x)y-\delta y\big)\,dt+\sigma_yy\,dB_y.
$$

Here $x=x(t)$ and $y=y(t)$ at time $t\ge0$ are the solution started from an initial value in the open positive quadrant $\{(x,y):x>0,\ y>0\}$, and $B_x,B_y$ are independent standard Brownian motions. The constant $\beta>0$ is the predator's interaction coefficient, $\delta>0$ its mortality rate, and $\sigma_x,\sigma_y>0$ are the noise intensities. The functional response $\varphi$ is continuous and nonnegative with $\varphi(0)=0$. The condition $\varphi\le1$ means $\varphi(x)\le1$ for all $x\ge0$.

Let $\mathcal E_y=[\lim_{t\to\infty}y(t)=0]$ be the event that the predator goes extinct eventually, that is, $y(t)\to0$ as $t\to\infty$. The symbol $\mathbb P$ denotes probability.

**Theorem.** If $\varphi\le1$ (bounded response) and $\sigma_y^2>2(\beta-\delta)$, then $\mathbb P(\mathcal E_y)=1$.

## Proof sketch

By Itô's formula, $d\log y\le(\beta-\delta-\sigma_y^2/2)\,dt+\sigma_y\,dB_y$ when $\varphi\le1$. As for the prey, the strong law for Brownian motion then gives $\limsup t^{-1}\log y\le\beta-\delta-\sigma_y^2/2<0$.

## Sources

- Andrés Sanchéz, Leon A. Valencia and Jorge M. Ramirez Osorio, "The Stochastic Gause Predator-Prey model: Noise-induced extinctions and invariance", *Mathematical Biosciences and Engineering* 22 (2025), 1999–2019, <https://doi.org/10.3934/mbe.2025073>. Preprint version: arXiv:2409.05237 (2024), Theorem 5, <https://doi.org/10.48550/arXiv.2409.05237>.
