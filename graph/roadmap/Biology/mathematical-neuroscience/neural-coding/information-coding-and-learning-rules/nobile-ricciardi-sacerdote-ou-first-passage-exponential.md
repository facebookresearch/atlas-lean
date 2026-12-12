# Nobile-Ricciardi-Sacerdote exponential asymptotics of OU first-passage densities

For the Ornstein-Uhlenbeck neuron model with a constant threshold, the first-passage time rescaled by its mean becomes exponentially distributed as the threshold grows, with uniform convergence of the rescaled density away from zero.

Let $dX_t = -\theta X_t\, dt + \sigma dW_t$ with $\theta, \sigma > 0$ and $X_0 = x_0$, let $S > x_0$ be a constant threshold, and let $g_S$ be the density of $T_S = \inf\{t > 0 : X_t = S\}$, with mean $m(S) = \mathbb{E} T_S < \infty$.

**Theorem (Nobile, Ricciardi and Sacerdote, 1985).** Under the hypotheses above, for every $\delta > 0$

$$
\lim_{S \to \infty}\ \sup_{u \ge \delta} \Big| m(S)\, g_S\big(m(S) u\big) - e^{-u} \Big| = 0 ,
$$

so $T_S / m(S)$ converges in distribution to a unit exponential. Separately, for each fixed $S$ the density has the tail $g_S(t) \sim c(S) e^{-\lambda_1(S) t}$ as $t \to \infty$, where $\lambda_1(S) > 0$ is the smallest eigenvalue of the associated Sturm-Liouville problem with absorbing boundary at $S$ and $c(S) > 0$, and $\lambda_1(S) m(S) \to 1$ as $S \to \infty$; the fixed-$S$ tail and the large-$S$ rescaled limit are distinct statements.

## Depends on

None.

## Proof depends on

- [Stationary Ornstein–Uhlenbeck process](../../../../Probability/stochastic-calculus/ornstein-uhlenbeck-process/is-stationary-ornstein-uhlenbeck.md)
- [Siegert formula](../../siegert-mean-first-passage-formula/integral-firing-time.md)
- [Existence for the Sturm–Liouville Dirichlet problem on the closed unit interval](../../../../Analysis/ordinary-differential-equations/sturm-liouville-dirichlet-problem/sturm-liouville-existence.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Laplace transform of the OU first-passage time in parabolic-cylinder functions.
2. Dominant pole lambda_1(S), its asymptotics lambda_1(S) m(S) -> 1, and the fixed-S exponential tail.
3. Uniform convergence of the rescaled density to the unit exponential away from zero.

## Sources

- [A. G. Nobile, L. M. Ricciardi and L. Sacerdote, *Exponential trends of Ornstein-Uhlenbeck first-passage-time densities*, J. Appl. Probab. 22 (1985), 360-369](https://doi.org/10.2307/3213779)
