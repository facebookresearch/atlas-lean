# Pinto-Ermentrout travelling pulses in synaptically coupled excitable networks

A neural field with Heaviside firing and slow linear recovery supports exactly two travelling pulses for small recovery rate, a fast and a slow one, with explicit equations for speed and width; the fast pulse is a front of the recovery-free field followed by a recovery-driven back.

Let $u_t = -u + \int_{\mathbb{R}} w(x - y)\, H\big(u(y,t) - \theta\big)\, dy - v$, $v_t = \varepsilon(u - \beta v)$ on $x \in \mathbb{R}$, with a nonnegative even kernel $w \in L^1$ of unit mass that is decreasing in $|x|$, threshold $0 < \theta < 1/2$, $\beta \ge 0$ and $0 < \varepsilon \ll 1$. A travelling pulse is a solution $u(x + ct)$, $c > 0$, that exceeds $\theta$ exactly on an interval of length $\Delta > 0$ and decays to rest at $\pm\infty$.

**Theorem (Pinto and Ermentrout, 2001).** Under the hypotheses above, travelling pulses correspond to solutions $(c, \Delta)$ of the two threshold-crossing equations obtained by integrating the linear system in the moving frame; for all sufficiently small $\varepsilon > 0$ there are exactly two solutions, a fast pulse and a slow pulse, and as $\varepsilon \to 0$ the fast pulse speed converges to the front speed $c_0$ of the field without recovery, which solves

$$
\theta = \int_0^{\infty} e^{-s} \int_{c_0 s}^{\infty} w(y)\, dy\, ds ,
$$

while its width $\Delta$ grows like $\varepsilon^{-1}$ because the back is set by the slow recovery variable reaching the level at which the active region can no longer sustain itself.

## Depends on

None.

## Proof depends on

- [Existence and uniqueness of the bistable front](../../travelling-fronts-in-bistable-neural-fields/exists-unique-travelling-front.md)
- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Travelling-coordinate formulation and threshold-crossing conditions for a pulse.
2. Speed and width equations and their two solution branches for small epsilon.
3. Singular-perturbation construction of the fast pulse and its limiting front speed.

## Sources

- [D. J. Pinto and G. B. Ermentrout, *Spatially structured activity in synaptically coupled neuronal networks: I. Traveling fronts and pulses*, SIAM J. Appl. Math. 62 (2001), 206-225](https://doi.org/10.1137/S0036139900346453)
