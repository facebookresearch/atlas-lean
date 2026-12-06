# Finite-N Kuramoto oscillator model

For an integer $N \ge 2$, natural frequencies $\omega = (\omega_1, \dots, \omega_N) \in \mathbb{R}^N$, and coupling strength $K \ge 0$, the **all-to-all Kuramoto model** is the smooth autonomous ODE system on $\mathbb{R}^N$ (or the $N$-torus $\mathbb{T}^N = (\mathbb{R}/2\pi\mathbb{Z})^N$) coupling every pair of phases through the sine of their phase difference with uniform strength $K / N$.

## Definition

Fix an integer $N \ge 2$, a natural-frequency vector $\omega = (\omega_1, \dots, \omega_N) \in \mathbb{R}^N$, and a coupling constant $K \ge 0$. The **all-to-all finite-$N$ Kuramoto model** is the $C^\infty$ vector field on $\mathbb{R}^N$ defined by

$$
\frac{d\theta_i}{dt} = \omega_i + \frac{K}{N} \sum_{j=1}^N \sin(\theta_j - \theta_i) \qquad (1 \le i \le N).
$$

The **mean natural frequency** is $\bar{\omega} = \frac{1}{N} \sum_{i=1}^N \omega_i$. A trajectory $\theta(t)$ is **frequency-synchronized** if $\lim_{t \to \infty} (\dot{\theta}_i(t) - \dot{\theta}_j(t)) = 0$ for all $i, j$, and **phase-locked** if all phase differences $\theta_i(t) - \theta_j(t)$ are constant in time.

## Depends on

- [Smooth dependence on initial data](../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/cont-diff-on-solutions.md)

## Proof depends on

None.

## Expansion

Derived here, not stated by the cited sources: because the right-hand side is $2\pi$-periodic in each coordinate and globally Lipschitz on $\mathbb{R}^N$ (with bounded derivatives), every initial phase vector $\theta(0) \in \mathbb{R}^N$ generates a unique global $C^\infty$ solution $\theta : \mathbb{R} \to \mathbb{R}^N$, which projects to a smooth flow on $\mathbb{T}^N$.

## Sources

- Y. Kuramoto, ["Self-entrainment of a population of coupled non-linear oscillators"](https://doi.org/10.1007/BFb0013365), in *International Symposium on Mathematical Problems in Theoretical Physics*, Lecture Notes in Physics 39, Springer, 1975, pp. 420–422.
- S. H. Strogatz, ["From Kuramoto to Crawford: exploring the onset of synchronization in populations of coupled oscillators"](https://doi.org/10.1016/S0167-2789(00)00094-4), *Physica D* 143 (2000), no. 1–4, 1–20, Section 2, Equation (2.1).
