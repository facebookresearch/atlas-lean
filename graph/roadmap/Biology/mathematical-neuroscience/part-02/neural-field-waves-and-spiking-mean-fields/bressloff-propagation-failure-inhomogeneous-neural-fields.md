# Bressloff propagation failure of fronts in inhomogeneous neural fields

In a neural field whose synaptic weights are periodically modulated in space at small amplitude, averaging reduces front motion to a phase equation, whose mean speed is explicit and vanishes, signalling propagation failure, once the modulation amplitude exceeds a critical value.

Let $u_t = -u + \int_{\mathbb{R}} w(x - y)\big(1 + \delta D'(y/\epsilon)\big) H\big(u(y,t) - \kappa\big) dy$ with even, positive, integrable, decreasing $w$ of unit mass, threshold $0 < \kappa < 1/2$, a smooth non-constant $1$-periodic function $D$ with zero mean, period $0 < \epsilon \ll 1$ and amplitude $0 < \delta \le \delta_1$ small, so that the homogeneous field ($\delta = 0$) has a travelling front of speed $c_0 > 0$. In this regime the averaging reduction below holds to leading order in $\epsilon$ and $\delta$, with an explicit non-constant $1$-periodic function $\Gamma$ determined by $w$, $\kappa$ and $D$; assume $\max\Gamma > 0$ and $\min\Gamma \le 0$, so that for $\delta \ge \delta_c$ the reduced phase velocity $c_0 - \delta\Gamma$ is positive somewhere and nonpositive somewhere, hence has a zero.

**Theorem (Bressloff, 2001).** Under the hypotheses above, to leading order in $\epsilon$ and $\delta$ the front position $\phi(t)$ satisfies the reduced equation $\dot\phi = c_0 - \delta\, \Gamma(\phi/\epsilon)$. For this reduced equation the mean speed is

$$
\bar c = \Big( \int_0^1 \frac{ds}{c_0 - \delta\, \Gamma(s)} \Big)^{-1} \quad \text{if } \delta < \delta_c = \frac{c_0}{\max \Gamma}, \qquad \bar c = 0 \ \text{if } \delta \ge \delta_c ,
$$

and if $\Gamma$ attains its maximum at a single point $s^*$ with $\Gamma''(s^*) < 0$, the reduced mean speed vanishes like $\sqrt{\delta_c - \delta}$ as $\delta \uparrow \delta_c$, the saddle-node scaling of propagation failure. These formulas are statements about the reduced equation; whether $\delta_c$ lies within the range of validity of the reduction for a given neural field, so that the full front actually pins, is not claimed here. For $D \equiv 0$ there is no modulation; that case is excluded.

## Depends on

None.

## Proof depends on

- [Existence and uniqueness of the bistable front](../../travelling-fronts-in-bistable-neural-fields/exists-unique-travelling-front.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Front solutions of the homogeneous neural field and their speed.
2. Averaging over the periodic inhomogeneity and the reduced phase equation for the front position.
3. Critical amplitude for propagation failure and the square-root scaling of the mean speed.

## Sources

- [P. C. Bressloff, *Traveling fronts and wave propagation failure in an inhomogeneous neural network*, Physica D 155 (2001), 83-100](<https://doi.org/10.1016/S0167-2789(01)00266-4>)
