# Newtonian potential ODE and unique decaying autocorrelation of SCS DMFT

Eliminating the effective Gaussian noise reduces the stationary SCS dynamical mean-field equation to conservative Newtonian motion in a one-dimensional potential, admitting only the zero state for $g \le 1$ and a unique decaying chaotic autocorrelation for $g > 1$.

**Theorem.** Let $\phi(x) = \tanh(x)$, and for $\Delta_0 > 0$ and $|\Delta| \le \Delta_0$ define the Gaussian firing-rate covariance $C(\Delta; \Delta_0) = \mathbb{E}[\phi(X_1)\phi(X_2)]$ for centered bivariate normal $(X_1, X_2)$ with $\operatorname{Var}(X_1) = \operatorname{Var}(X_2) = \Delta_0$ and $\operatorname{Cov}(X_1, X_2) = \Delta$. Define the *effective potential*

$$
V(\Delta; \Delta_0) = -\frac{1}{2}\Delta^2 + g^2 \int_0^\Delta C(u; \Delta_0)\, du.
$$

1. Every stationary DMFT autocorrelation $\Delta(\tau)$ satisfies the conservative second-order ODE

    $$
    \frac{d^2\Delta}{d\tau^2} = \Delta - g^2 C(\Delta; \Delta_0) = -\frac{\partial V}{\partial \Delta}(\Delta; \Delta_0), \qquad \Delta(0) = \Delta_0,\; \dot{\Delta}(0) = 0,
    $$

    with conserved energy $\frac{1}{2}\dot{\Delta}^2 + V(\Delta; \Delta_0)$ equal to $V(\Delta_0; \Delta_0)$.

2. For $0 < g \le 1$, $\Delta(\tau) \equiv 0$ is the unique solution satisfying $|\Delta(\tau)| \le \Delta_0$. For every $g > 1$, there exists a unique strictly positive variance $\Delta_0^*(g) > 0$ solving the zero-energy homoclinic condition $V(\Delta_0^*; \Delta_0^*) = 0$, giving the unique decaying autocorrelation solution ($\Delta(\tau) \to 0$ as $|\tau| \to \infty$).

**Derivation.** Applying $(\frac{d}{dt} + 1)$ to $x(t)$ and $(-\frac{d}{d\tau} + 1)$ to $x(t + \tau)$ gives $(1 - \partial_\tau^2)\Delta(\tau) = g^2 C(\Delta(\tau); \Delta_0)$, which is $\ddot{\Delta} = -\partial_\Delta V$. Since $\partial_\Delta C = \mathbb{E}[\phi'(X_1)\phi'(X_2)] \le 1$ by Price's theorem (with strict inequality for $\Delta_0 > 0$), for $g \le 1$ one has $V(\Delta; \Delta_0) < 0$ for all $\Delta > 0$, ruling out nonzero solutions with $|\Delta(\tau)| \le \Delta_0$. For $g > 1$, $V(\Delta_0; \Delta_0)$ changes sign from positive at small $\Delta_0$ to negative at large $\Delta_0$, giving existence by the intermediate value theorem, with uniqueness of $\Delta_0^*(g)$ for $\tanh$ established in Sompolinsky, Crisanti, and Sommers (1988).

## Depends on

- [Dynamical mean-field effective Gaussian process of random rate networks](scs-dynamical-mean-field-gaussian-process.md)

## Proof depends on

- [Dynamical mean-field effective Gaussian process of random rate networks](scs-dynamical-mean-field-gaussian-process.md)

## Sources

- H. Sompolinsky, A. Crisanti, and H. J. Sommers, "Chaos in random neural networks," *Physical Review Letters* 61(3) (1988), 259–262, Eqs. (6)–(9). <https://doi.org/10.1103/PhysRevLett.61.259>
- J. Schuecker, S. Goedeke, and M. Helias, "Optimal sequence memory in driven random networks," *Physical Review X* 8(4) (2018), 041029. <https://doi.org/10.1103/PhysRevX.8.041029>
