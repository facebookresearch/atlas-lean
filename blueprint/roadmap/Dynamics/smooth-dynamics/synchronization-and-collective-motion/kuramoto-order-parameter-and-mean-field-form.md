# Kuramoto complex order parameter and mean-field form

For $N \ge 2$ phases $\theta_1, \dots, \theta_N \in \mathbb{R}$, the complex Kuramoto order parameter $Z(\theta) = \frac{1}{N}\sum_j e^{\mathrm{i}\theta_j}$ (written $r e^{\mathrm{i}\psi}$) satisfies $r \in [0, 1]$ and rewrites the all-to-all Kuramoto equations in exact mean-field form $\dot{\theta}_i = \omega_i + K r \sin(\psi - \theta_i)$, while the mean phase moves at constant speed $\bar{\omega}$.

## Statement

Let $N \ge 2$, $\omega \in \mathbb{R}^N$, and $K \ge 0$, and let $\theta : \mathbb{R} \to \mathbb{R}^N$ solve the finite-$N$ Kuramoto model. Define the **complex order parameter** $Z(\theta) \in \mathbb{C}$ by

$$
Z(\theta) = \frac{1}{N} \sum_{j=1}^N e^{\mathrm{i}\theta_j}.
$$

Writing $r = |Z(\theta)| \in [0, 1]$, and choosing any $\psi \in \mathbb{R}$ with $Z(\theta) = r e^{\mathrm{i}\psi}$ (arbitrary when $r = 0$):

1. (**Exact mean-field coupling identity.**) For every $i \in \{1, \dots, N\}$,

    $$
    \frac{1}{N} \sum_{j=1}^N \sin(\theta_j - \theta_i) = \operatorname{Im}\bigl(Z(\theta)\, e^{-\mathrm{i}\theta_i}\bigr) = r \sin(\psi - \theta_i),
    $$

    so each oscillator obeys $\dot{\theta}_i = \omega_i + K r \sin(\psi - \theta_i)$.

2. (**Mean-phase conservation.**) The average phase $\bar{\theta}(t) = \frac{1}{N}\sum_{i=1}^N \theta_i(t)$ satisfies $\dot{\bar{\theta}}(t) = \bar{\omega}$ for all $t \in \mathbb{R}$, so $\bar{\theta}(t) = \bar{\theta}(0) + \bar{\omega} t$.
3. (**Rotational symmetry.**) Shifting to the co-rotating frame $\tilde{\theta}_i(t) = \theta_i(t) - \bar{\omega} t$ leaves the Kuramoto equations invariant with zero-mean shifted frequencies $\tilde{\omega}_i = \omega_i - \bar{\omega}$.

## Proof idea

Multiply $Z(\theta) = \frac{1}{N}\sum_{j=1}^N e^{\mathrm{i}\theta_j}$ by $e^{-\mathrm{i}\theta_i}$ and take imaginary parts:

$$
\operatorname{Im}\bigl(r e^{\mathrm{i}(\psi - \theta_i)}\bigr) = r \sin(\psi - \theta_i) = \frac{1}{N} \sum_{j=1}^N \sin(\theta_j - \theta_i),
$$

with $r \le 1$ by the triangle inequality. Summing $\dot{\theta}_i$ over $i = 1, \dots, N$ cancels the double sum $\sum_{i,j} \sin(\theta_j - \theta_i) = 0$ by oddness of $\sin$, yielding $\dot{\bar{\theta}} = \bar{\omega}$.

## Depends on

- [Finite-N Kuramoto oscillator model](finite-kuramoto-model.md)

## Proof depends on

- [Finite-N Kuramoto oscillator model](finite-kuramoto-model.md)

## Sources

- S. H. Strogatz, ["From Kuramoto to Crawford: exploring the onset of synchronization in populations of coupled oscillators"](https://doi.org/10.1016/S0167-2789(00)00094-4), *Physica D* 143 (2000), no. 1–4, 1–20, Section 2, Equations (2.2)–(2.4).
- J. A. Acebrón, L. L. Bonilla, C. J. Pérez Vicente, F. Ritort, and R. Spigler, ["The Kuramoto model: A simple paradigm for synchronization phenomena"](https://doi.org/10.1103/RevModPhys.77.137), *Reviews of Modern Physics* 77 (2005), no. 1, 137–185, Section II.A.
