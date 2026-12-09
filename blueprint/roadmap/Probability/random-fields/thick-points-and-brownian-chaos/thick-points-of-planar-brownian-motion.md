# Thick points of planar Brownian occupation time

An $a$-thick point of planar Brownian motion is a point in the plane where the occupation time of shrinking disks $D(x, \varepsilon)$ grows at the unusually large squared-logarithmic scale $a\,\varepsilon^2 (\log(1/\varepsilon))^2$.

Let $(B_t)_{t \ge 0}$ be a standard planar Brownian motion in $\mathbb{R}^2$ started at $B_0 = 0$ (with generator $\frac{1}{2}\Delta$), and let $\tau$ be either a fixed deterministic horizon $T \in (0, \infty)$ or the first exit time $\theta_D := \inf\{t \ge 0 : B_t \notin D\}$ from a bounded open domain $D \subset \mathbb{R}^2$ containing $0$ (such as the unit disk $D(0, 1)$). The **occupation measure** of $B$ up to $\tau$ is the random finite Borel measure

$$
\mu_\tau(A) := \int_0^\tau \mathbf{1}_A(B_s)\, ds, \qquad A \subseteq \mathbb{R}^2 \text{ Borel}.
$$

For a thickness parameter $a > 0$, the set of **$a$-thick points** (in the exact-limit, or **perfectly thick**, sense of Dembo–Peres–Rosen–Zeitouni) in $D$ is defined by

$$
\mathcal{T}_a(D; \tau) := \left\{x \in D : \lim_{\varepsilon \downarrow 0} \frac{\mu_\tau\bigl(D(x, \varepsilon)\bigr)}{\varepsilon^2 (\log(1/\varepsilon))^2} = a\right\},
$$

where $D(x, \varepsilon) := \{y \in \mathbb{R}^2 : |y - x| < \varepsilon\}$ denotes the open Euclidean disk of radius $\varepsilon$ centered at $x$. The corresponding **$\limsup$-thick point set** replaces $\lim_{\varepsilon \downarrow 0}$ with $\limsup_{\varepsilon \downarrow 0} \ge a$. Because $\mathbb{E}[\mu_\tau(D(x, \varepsilon))] = \Theta(\varepsilon^2 \log(1/\varepsilon))$ for typical points, thick points experience an extra factor of $\log(1/\varepsilon)$ in local occupation time.

## Depends on

- [Multidimensional Brownian motion](../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)

## Proof depends on

- [Multidimensional Brownian motion](../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)

## Sources

- A. Dembo, Y. Peres, J. Rosen, and O. Zeitouni, *Thick points for planar Brownian motion and the Erdős–Taylor conjecture on random walk*, Acta Math. 186 (2001), 239–270, [Springer](https://doi.org/10.1007/BF02401841), Section 1, Equations (1.5) and (1.8).
