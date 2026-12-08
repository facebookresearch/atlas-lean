# Prey extinction forces predator extinction

This page is about eventual extinction in the stochastic Gause predator–prey model. It asks what happens to the predator on the event that the prey population tends to zero.

In nondimensional form, consider prey $x$ with logistic growth, predators $y$, and independent multiplicative white noise:

$$
dx=\big(x(1-x)-\varphi(x)y\big)\,dt+\sigma_xx\,dB_x,\qquad dy=\big(\beta\varphi(x)y-\delta y\big)\,dt+\sigma_yy\,dB_y.
$$

Here $x=x(t)$ and $y=y(t)$ at time $t\ge0$ are the solution started from an initial value in the open positive quadrant $\{(x,y):x>0,\ y>0\}$, and $B_x,B_y$ are independent standard Brownian motions. The constant $\beta>0$ is the predator's interaction coefficient, $\delta>0$ its mortality rate, and $\sigma_x,\sigma_y>0$ are the noise intensities. The functional response $\varphi$ is continuous and nonnegative with $\varphi(0)=0$ and $\sup_{x>0}\varphi(x)/x\le1$ (sub-linear).

The prey-extinction event $\mathcal E_x$ (also written $E_x$) is the event that $x(t)\to0$ as $t\to\infty$, that is, $\mathcal E_x=[\lim_{t\to\infty}x(t)=0]$, the event that the prey goes extinct eventually. The predator-extinction event $\mathcal E_y$ (also written $E_y$) is the event that $y(t)\to0$ as $t\to\infty$, that is, $\mathcal E_y=[\lim_{t\to\infty}y(t)=0]$, the event that the predator goes extinct eventually. The symbol $\mathbb P$ denotes probability, and $\mathbb P(\mathcal E_y\mid\mathcal E_x)$ is the conditional probability of the event $\mathcal E_y$ given the event $\mathcal E_x$.

**Proposition.** Prey extinction forces predator extinction: $\mathbb P(\mathcal E_y\mid\mathcal E_x)=1$.

## Sources

- Andrés Sanchéz, Leon A. Valencia and Jorge M. Ramirez Osorio, "The Stochastic Gause Predator-Prey model: Noise-induced extinctions and invariance", *Mathematical Biosciences and Engineering* 22 (2025), 1999–2019, <https://doi.org/10.3934/mbe.2025073>. Preprint version: arXiv:2409.05237 (2024), Proposition 3, <https://doi.org/10.48550/arXiv.2409.05237>.
