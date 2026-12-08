# Moment bound for the stochastic Gause model

This page is about the long-time size of solutions of the stochastic Gause predator–prey model. It asks whether mixed fractional moments of the prey and predator populations stay controlled for all time.

In nondimensional form, consider prey $x$ with logistic growth, predators $y$, and independent multiplicative white noise:

$$
dx=\big(x(1-x)-\varphi(x)y\big)\,dt+\sigma_xx\,dB_x,\qquad dy=\big(\beta\varphi(x)y-\delta y\big)\,dt+\sigma_yy\,dB_y.
$$

Here $x=x(t)$ and $y=y(t)$ at time $t\ge0$ are the solution started from an initial value in the open positive quadrant $\mathbb R^2_+=\{(x,y):x>0,\ y>0\}$, and $B_x,B_y$ are independent standard Brownian motions. The constant $\beta>0$ is the predator's interaction coefficient, $\delta>0$ its mortality rate, and $\sigma_x,\sigma_y>0$ are the noise intensities. The functional response $\varphi$ is continuous and nonnegative with $\varphi(0)=0$ and $\sup_{x>0}\varphi(x)/x\le1$ (sub-linear). The symbol $\mathbb E$ denotes expectation, and $\theta_1,\theta_2$ are the exponents of the prey and predator in the moment.

**Theorem.** For $\theta_1,\theta_2>0$ with $\theta_1+\theta_2<\tfrac12$, the moment $\mathbb E[x^{\theta_1}y^{\theta_2}]$ is bounded uniformly in time, with explicit constants.

## Sources

- Andrés Sanchéz, Leon A. Valencia and Jorge M. Ramirez Osorio, "The Stochastic Gause Predator-Prey model: Noise-induced extinctions and invariance", *Mathematical Biosciences and Engineering* 22 (2025), 1999–2019, <https://doi.org/10.3934/mbe.2025073>. Preprint version: arXiv:2409.05237 (2024), Theorem 2, <https://doi.org/10.48550/arXiv.2409.05237>.
