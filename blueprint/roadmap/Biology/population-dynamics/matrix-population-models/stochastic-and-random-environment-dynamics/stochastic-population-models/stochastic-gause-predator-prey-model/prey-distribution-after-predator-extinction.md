# Prey distribution after predator extinction

This page is about the prey in the stochastic Gause predator–prey model after the predator dies out. It asks how the prey population is distributed in the long run when the noise on the prey is moderate.

In nondimensional form, consider prey $x$ with logistic growth, predators $y$, and independent multiplicative white noise:

$$
dx=\big(x(1-x)-\varphi(x)y\big)\,dt+\sigma_xx\,dB_x,\qquad dy=\big(\beta\varphi(x)y-\delta y\big)\,dt+\sigma_yy\,dB_y.
$$

Here $x=x(t)$ and $y=y(t)$ at time $t\ge0$ are the solution started from an initial value in the open positive quadrant $\{(x,y):x>0,\ y>0\}$, and $B_x,B_y$ are independent standard Brownian motions. The constant $\beta>0$ is the predator's interaction coefficient, $\delta>0$ its mortality rate, and $\sigma_x,\sigma_y>0$ are the noise intensities. The functional response $\varphi$ is continuous and nonnegative with $\varphi(0)=0$ and $\sup_{x>0}\varphi(x)/x\le1$ (sub-linear).

Let $\mathcal E_y=[\lim_{t\to\infty}y(t)=0]$ be the event that the predator goes extinct eventually, that is, $y(t)\to0$ as $t\to\infty$. A statement holds on $\mathcal E_y$ when it holds conditionally on that event. For the limit random variable $\tilde X$, $f_{\tilde X}$ denotes its probability density function, $\propto$ means equal up to a positive normalizing constant, and $\log$ is the natural logarithm. The stochastic logistic equation is $d\tilde x=\tilde x(1-\tilde x)\,dt+\sigma_x\tilde x\,dB_x$.

**Theorem.** If $\sigma_x^2<2$, then on $\mathcal E_y$ the prey converges in distribution to $\tilde X>0$ with density
$$
f_{\tilde X}(x)\propto\frac{1}{\sigma_x^2x^2}\exp\Big(\frac{2(1-x+\log x)}{\sigma_x^2}\Big),\qquad x>0,
$$
the stationary law of the stochastic logistic equation.

## Proof sketch

Once $y\to0$, the prey equation is asymptotically the stochastic logistic SDE, whose scale and speed densities give the stated gamma-type law.

## Sources

- Andrés Sanchéz, Leon A. Valencia and Jorge M. Ramirez Osorio, "The Stochastic Gause Predator-Prey model: Noise-induced extinctions and invariance", *Mathematical Biosciences and Engineering* 22 (2025), 1999–2019, <https://doi.org/10.3934/mbe.2025073>. Preprint version: arXiv:2409.05237 (2024), Theorem 6, <https://doi.org/10.48550/arXiv.2409.05237>.
