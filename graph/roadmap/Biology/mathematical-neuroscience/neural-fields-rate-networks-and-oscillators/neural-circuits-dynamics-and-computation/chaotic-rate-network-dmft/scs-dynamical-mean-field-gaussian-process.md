# Dynamical mean-field effective Gaussian process of random rate networks

In the infinite-size dynamical mean-field limit of the Sompolinsky–Crisanti–Sommers network, each neuron obeys a scalar linear relaxation ODE driven by a self-consistent centered Gaussian process whose covariance matches $g^2$ times the single-unit firing-rate covariance.

**Definition.** Fix coupling gain $g > 0$ and odd bounded smooth gain $\phi$ with $\phi(0) = 0, \phi'(0) = 1$. The *stationary dynamical mean-field theory (DMFT)* of the SCS network is the coupled system for a stationary centered Gaussian process $\eta(t)$ and the resulting scalar state process $x(t)$ solving

$$
\frac{dx}{dt} = -x(t) + \eta(t),
$$

subject to the self-consistency closure for all time lags $\tau \in \mathbb{R}$:

$$
\mathbb{E}\bigl[\eta(t)\eta(t + \tau)\bigr] = g^2\, C(\tau), \qquad C(\tau) = \mathbb{E}\bigl[\phi(x(t))\,\phi(x(t + \tau))\bigr].
$$

Because $x(t) = \int_{-\infty}^t e^{-(t - s)}\eta(s)\, ds$ is a linear filter of the centered Gaussian process $\eta$, $x(t)$ is itself a stationary centered Gaussian process characterized completely by its autocorrelation function $\Delta(\tau) = \mathbb{E}[x(t) x(t + \tau)]$ (with variance $\Delta_0 = \Delta(0) \ge 0$).

## Depends on

- [Sompolinsky–Crisanti–Sommers random recurrent rate network](sompolinsky-crisanti-sommers-random-rate-network.md)

## Proof depends on

None.

## Sources

- H. Sompolinsky, A. Crisanti, and H. J. Sommers, "Chaos in random neural networks," *Physical Review Letters* 61(3) (1988), 259–262, Eqs. (3)–(5). <https://doi.org/10.1103/PhysRevLett.61.259>
- A. Crisanti and H. Sompolinsky, "Path integral approach to random neural networks," *Physical Review E* 98(6) (2018), 062120. <https://doi.org/10.1103/PhysRevE.98.062120>
