# Equilibria of the two-delay model are symmetric

This page is about the equilibria of a lumped model of two identical neocortical populations that are coupled with two delays. It answers whether the two populations can rest at different constant activity levels, and which constant state always exists.

Two identical cortical populations $x_1, x_2$ with delayed self-inhibition (delay $\tau_1$) and delayed mutual excitation (delay $\tau_2$) are modelled, after non-dimensionalization, by

$$\dot x_1(t) = -x_1(t) - \alpha_1 S\big(\beta_1 x_1(t - \tau_1)\big) + \alpha_2 S\big(\beta_2 x_2(t - \tau_2)\big),$$

$$\dot x_2(t) = -x_2(t) - \alpha_1 S\big(\beta_1 x_2(t - \tau_1)\big) + \alpha_2 S\big(\beta_2 x_1(t - \tau_2)\big),$$

with $\alpha_i, \beta_i, \tau_i > 0$ and $S$ smooth with $S' > 0$ (so strictly increasing), $S(0) = 0$, $S'(0) = 1$.

Write the system as $\dot x(t) = f(x_t)$, where $x = (x_1, x_2)$, $x_t(\theta) = x(t + \theta)$ for $\theta \in [-h, 0]$ and $h = \max(\tau_1, \tau_2)$, so that $f$ maps $C([-h, 0], \mathbb{R}^2)$ to $\mathbb{R}^2$. An equilibrium is a point $x^* \in \mathbb{R}^2$, read as a constant function, with $f(x^*) = 0$. It is symmetric when its two components are equal. In the statement below, the common value of the two components is again written $x^* \in \mathbb{R}$.

**Theorem.** Every equilibrium is symmetric: $f(x^*) = 0$ implies $x^* = (x^*, x^*)$. The origin is always an equilibrium.

## Expansion

For equilibria define $H(x) = \beta_2^{-1} S^{-1}\big(\alpha_2^{-1}(x + \alpha_1 S(\beta_1 x))\big)$, which is strictly increasing. Equilibria satisfy $x_2^* = H(x_1^*)$ and $x_1^* = H(x_2^*)$, and $x_1^* < x_2^*$ would give $x_2^* = H(x_1^*) < H(x_2^*) = x_1^*$, a contradiction.

## Sources

- S. Visser, H. G. E. Meijer, M. J. A. M. van Putten, S. A. van Gils, Analysis of stability and bifurcations of fixed points and periodic solutions of a lumped model of neocortex with two delays, Journal of Mathematical Neuroscience 2 (2012), Section 2.1 (Theorem 1). <https://doi.org/10.1186/2190-8567-2-8> PMCID: PMC3478171
