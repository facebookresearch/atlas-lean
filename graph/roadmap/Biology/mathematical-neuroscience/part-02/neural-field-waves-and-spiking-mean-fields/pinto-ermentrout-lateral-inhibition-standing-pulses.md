# Pinto-Ermentrout standing pulses under lateral inhibition

In a two-population excitatory-inhibitory neural field with Heaviside firing, lateral inhibition supports stationary localized pulses; as the inhibitory time constant grows, a stationary pulse loses stability to a travelling pulse or a breathing oscillation.

Let $u_t = -u + w_{ee} \ast H(u - \theta_e) - w_{ie} \ast H(v - \theta_i)$, $\tau v_t = -v + w_{ei} \ast H(u - \theta_e) - w_{ii} \ast H(v - \theta_i)$ on $x \in \mathbb{R}$, with nonnegative even integrable kernels $w_{ab}$, thresholds $\theta_e, \theta_i > 0$, inhibitory time constant $\tau > 0$, and $\ast$ spatial convolution. A standing pulse is a stationary solution with $u > \theta_e$ exactly on an interval of half-width $a$ and $v > \theta_i$ on an interval of half-width $b$.

**Theorem (Pinto and Ermentrout, 2001).** Under the hypotheses above, a standing pulse with half-widths $(a, b)$ exists if and only if $(a, b)$ solves the two threshold equations below and the resulting profiles satisfy the interval consistency conditions $u > \theta_e$ exactly on $(-a, a)$ and $v > \theta_i$ exactly on $(-b, b)$:

$$
\int_0^{2a} w_{ee}(y)\, dy - \int_{a - b}^{a + b} w_{ie}(y)\, dy = \theta_e, \qquad \int_{b - a}^{b + a} w_{ei}(y)\, dy - \int_0^{2b} w_{ii}(y)\, dy = \theta_i ,
$$

Perturbations of the four interface positions split by symmetry into even (width) and odd (translation) modes, each governed by an explicit $2 \times 2$ eigenvalue problem. For the kernels and parameter regime analysed by the authors, with inhibition broader than excitation, a stable pulse at small $\tau$ loses stability at a critical $\tau_c$, through a real eigenvalue of the odd mode (onset of a travelling pulse) or a complex pair of the even mode (breathing oscillation); without coupling between the populations no such $\tau$-driven instability arises.

## Depends on

- [Pinto-Ermentrout travelling pulses in synaptically coupled excitable networks](pinto-ermentrout-neural-field-travelling-pulses.md)

## Proof depends on

- [Amari's stability criterion for bump widths](../../amari-neural-field-bump-solutions/width-stability.md)
- [Statement of the local Hopf bifurcation theorem on ℝᴺ](../../../systems-biology/regulatory-and-signalling-circuits/three-variable-repressilator/hopf-bifurcation-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Two-population neural field and the stationary pulse ansatz.
2. Width equations and existence conditions.
3. Interface-perturbation stability problem and instability as the inhibitory time constant grows.

## Sources

- [D. J. Pinto and G. B. Ermentrout, *Spatially structured activity in synaptically coupled neuronal networks: II. Lateral inhibition and standing pulses*, SIAM J. Appl. Math. 62 (2001), 226-243](https://doi.org/10.1137/S0036139900346465)
