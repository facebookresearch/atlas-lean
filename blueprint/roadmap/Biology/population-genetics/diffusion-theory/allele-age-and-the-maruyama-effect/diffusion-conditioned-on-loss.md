# A one-dimensional diffusion conditioned on loss

Let $b$ and $a$ satisfy the [standing regularity hypotheses](../selection-duality-and-general-one-dimensional-di/is-regular-diffusion.md) on $(0, 1)$, with [scale density](../selection-duality-and-general-one-dimensional-di/scale-density.md) $\psi$, [scale function](../selection-duality-and-general-one-dimensional-di/scale-function.md) $S$ (so $S(0) = 0$ and $S' = \psi$), [Green's function](../selection-duality-and-general-one-dimensional-di/green-function.md) $G$ and [backward generator](../selection-duality-and-general-one-dimensional-di/diffusion-generator.md) $L = L_{b,a}$, $Lf = \frac12af'' + bf'$. Let $X$, under laws $(P_x)_{x \in [0, 1]}$ with $P_x(X_0 = x) = 1$, be a time-homogeneous strong Markov process on $[0, 1]$ with continuous paths that solves the [martingale problem](../../../../Probability/markov-chains/martingale-problems/martingale-problems-generic-definition.md) for $L$ with the test functions twice continuously differentiable with compact support in $(0, 1)$, with respect to its natural filtration under every $P_x$. Write $T_y = \inf\{t \ge 0 : X_t = y\}$ and $\tau = T_0 \wedge T_1$, and suppose that $0$ and $1$ are absorbing, $X_t = X_\tau$ for $t \ge \tau$, that $P_x(T_0 < \infty) > 0$ and $P_x(T_1 < \infty) > 0$ for every $x \in (0, 1)$, and that, for $t > 0$ and $x \in (0, 1)$, the restriction of the law of $X_t$ under $P_x$ to $(0, 1)$ has a density $p_t(x, \cdot)$. Then for $x \in (0, 1)$ the probability of loss is

$$h(x) = P_x(T_0 < T_1) = \frac{S(1) - S(x)}{S(1)} > 0,$$

and under the conditioned law $\bar P_x = P_x(\,\cdot \mid T_0 < T_1)$:

1. for every $t > 0$ the restriction of the law of $X_t$ to $(0, 1)$ has the density $\bar p_t(x, y) = p_t(x, y)\,h(y)/h(x)$;
2. the expected time that $X$ spends in $(y, y + dy)$ before $\tau$ is $\bar G(x, y)\,dy$, with $\bar G(x, y) = G(x, y)\,h(y)/h(x)$;
3. $X$ moves with the same infinitesimal variance $a$ and the infinitesimal mean

    $$\bar b(y) = b(y) + a(y)\frac{h'(y)}{h(y)} = b(y) - \frac{a(y)\,\psi(y)}{S(1) - S(y)}, \qquad 0 < y < 1:$$

    for every $f$ twice continuously differentiable with compact support in $(0, 1)$, $\lim_{t \downarrow 0}\bigl(\bar E_x f(X_t) - f(x)\bigr)/t = h(x)^{-1}L(hf)(x) = \frac12a(x)f''(x) + \bar b(x)f'(x)$.

## Remarks

Durrett defines a diffusion by its infinitesimal generator, $\frac{d}{dt}E_xf(X_t)|_{t=0} = Lf(x)$. When $0$ and $1$ can both be reached from every point of $(0, 1)$, his Theorem 7.6 gives $\sup_xE_x\tau < \infty$, so $P_x(\tau < \infty) = 1$, which the hitting probabilities (7.19) and the [exit probabilities at process level](../selection-duality-and-general-one-dimensional-di/scale-function-and-exit-probabilities-for-one-di.md) need. He states the conditioned transition density and Green's function for conditioning on fixation, with $h(x) = P_x(T_1 < T_0)$, and says that the same result holds for conditioning on loss with $h(x) = P_x(T_0 < T_1)$; he computes the generator for any such $h$ with $Lh = 0$, which is (7.52), and notes that it agrees with equation (32) of W. J. Ewens, *Theor. Popul. Biol.* 4 (1973), 21–30. The loss probability is his (7.19) with $y = 0$ and $z = 1$; with $\phi = S$ it gives $h' = -\psi/S(1)$, so $ah'/h = -a\psi/(S(1) - S)$.

Clause 1 needs the absorption: by the Markov property at time $t$, $P_x(X_t \in A,\ T_0 < T_1) = E_x[h(X_t);\ X_t \in A]$ for Borel $A \subseteq (0, 1)$, since $X_t \in (0, 1)$ means $t < \tau$. Without absorption it fails, as for Brownian motion reflected at $0$ and $1$. In clause 3, $hf$ is twice continuously differentiable with compact support in $(0, 1)$, as $S$ is [twice continuously differentiable on $(0, 1)$](../selection-duality-and-general-one-dimensional-di/cont-diff-on-scale-function.md), and $\bar E_xf(X_t) = E_x[(hf)(X_t)]/h(x)$, as $f$ vanishes at $0$ and $1$. For the neutral Wright–Fisher diffusion, $a(y) = y(1 - y)$ and $b = 0$, so $h(y) = 1 - y$ and $\bar b(y) = -y$; the mean [age of a neutral allele](neutral-age-as-conditional-loss-time.md) is the mean time to absorption of this conditioned diffusion. Conditioning on fixation instead gives the [sojourn density conditioned on fixation](../selection-duality-and-general-one-dimensional-di/conditional-green.md), $G(x, y)\,u(y)/u(x)$ with $u = 1 - h$.

## Depends on

- [Standing regularity hypotheses for a diffusion on $(0, 1)$](../selection-duality-and-general-one-dimensional-di/is-regular-diffusion.md)
- [Scale density of a one-dimensional diffusion](../selection-duality-and-general-one-dimensional-di/scale-density.md)
- [Scale function of a one-dimensional diffusion](../selection-duality-and-general-one-dimensional-di/scale-function.md)
- [Dirichlet Green's function of a one-dimensional diffusion](../selection-duality-and-general-one-dimensional-di/green-function.md)
- [Backward generator of a one-dimensional diffusion](../selection-duality-and-general-one-dimensional-di/diffusion-generator.md)
- [Martingale problems](../../../../Probability/markov-chains/martingale-problems/martingale-problems-generic-definition.md)

## Proof depends on

- [Scale function and exit probabilities for one-dimensional diffusions (process level)](../selection-duality-and-general-one-dimensional-di/scale-function-and-exit-probabilities-for-one-di.md)
- [Green function, occupation times and mean exit times of a one-dimensional diffusion](../selection-duality-and-general-one-dimensional-di/green-function-occupation-times-and-mean-exit-ti.md)
- [Derivative of the scale function is the scale density](../selection-duality-and-general-one-dimensional-di/has-deriv-at-scale-function.md)
- [The scale function of a regular diffusion is C² on (0, 1)](../selection-duality-and-general-one-dimensional-di/cont-diff-on-scale-function.md)
- [Scale function is strictly increasing](../selection-duality-and-general-one-dimensional-di/strict-mono-on-scale-function.md)
- [Optional stopping theorem in continuous time](../../../../Probability/martingales/optional-stopping-theorem/stopped-value-ae-eq-cond-exp-of-le-of-co.md)
- [Hitting times of closed sets by continuous adapted processes are stopping times](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/hitting-times-of-closed-sets-by-continuous-adapt.md)

## Sources

- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), <https://doi.org/10.1007/978-0-387-78168-6>: Section 7.9, pp. 287–288, the conditioned transition density, (7.51) and (7.52); Section 7.1, p. 250, the definition of a diffusion; Theorem 7.6, p. 263, the finite mean exit time; Theorem 7.7, p. 263, and (7.19), p. 264, the hitting probabilities; Theorem 7.16 and (7.34), p. 277, the Green's function. Section, equation and page numbers as in the author's copy of the second edition, <https://www.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf>.
