# Linear-transducer limit at fine 2AFC thresholds

This page concerns the 2AFC psychometric function of an observer who passes each stimulus through a transducer and adds internal noise, when the threshold is very small. It asks how the threshold-normalized psychometric function and the transducer factor of the fitted Weibull slope behave as the threshold tends to zero.

**Model.** In a 2AFC task a pedestal stimulus of value $x$ and a target of value $x + \Delta x$, $\Delta x \ge 0$, are presented; the observer transduces each by a strictly increasing function $f$, adds internal noise and picks the larger internal value. The difference of the two noisy internal values is $f(x + \Delta x) - f(x)$ plus a noise sample with an even-symmetric density, whose CDF is $G$, and $G^{-1}$ denotes the inverse of $G$. The probability of a correct response is

$$P(\Delta x) = G\big(f(x+\Delta x) - f(x)\big),$$

which rises from $1/2$ at $\Delta x = 0$. Let the threshold $\Delta x_\theta > 0$ be the stimulus difference at which $P(\Delta x_\theta) = p_\theta$ for a chosen performance level $p_\theta \in (1/2, 1)$.

**Threshold-normalized form.** By [Threshold-normalized 2AFC psychometric function](threshold-normalized-2afc-psychometric-function.md), $P(\Delta x) = G\big(G^{-1}(p_\theta)\,(f(x+\Delta x) - f(x))/(f(x+\Delta x_\theta) - f(x))\big)$. Written as a function of the ratio $s = \Delta x/\Delta x_\theta \ge 0$, this is the threshold-normalized psychometric function
$$s \mapsto G\!\left(G^{-1}(p_\theta)\,\frac{f(x + s\Delta x_\theta) - f(x)}{f(x+\Delta x_\theta) - f(x)}\right).$$

**Weibull slope.** When a Weibull function is fitted to the psychometric function, its slope parameter $\beta$ factors approximately into a noise factor $\beta_{\text{noise}}$, which depends only on the shape of the noise CDF $G$, and a transducer factor
$$\beta^{\mathrm{Transducer}} = \frac{f'(x+\Delta x_\theta)\,\Delta x_\theta}{f(x+\Delta x_\theta) - f(x)},$$
where $f'$ is the derivative of $f$.

**Theorem.** If $f$ is differentiable at the pedestal with $0 < f'(x) < \infty$, then for each fixed ratio $s = \Delta x/\Delta x_\theta$,
$$\frac{f(x + s\Delta x_\theta) - f(x)}{f(x+\Delta x_\theta) - f(x)} \to s \quad (\Delta x_\theta \to 0),$$
so the threshold-normalized psychometric function tends to $G(G^{-1}(p_\theta)\,s)$, that of a linear transducer. If moreover $f'$ exists near $x$ and is continuous at $x$, the transducer factor of the best-fitting Weibull slope, $\beta^{\mathrm{Transducer}} = f'(x+\Delta x_\theta)\,\Delta x_\theta/\big(f(x+\Delta x_\theta) - f(x)\big)$, tends to its linear-transducer value $1$. The conclusion can fail where $f'(x) \in \{0, \infty\}$, as for power-function transducers at zero pedestal (contrast detection).

## Expansion

For a power transducer $f(x) = x^q$ at zero pedestal the transducer factor is $q$, recovering Pelli's relation $\beta \approx q\,\beta_{\text{noise}}$.

## Sources

- K. A. May and J. A. Solomon, "Four theorems on the psychometric function", PLoS ONE 8(10) (2013) e74815, Theorem 3, <https://doi.org/10.1371/journal.pone.0074815>, PMCID PMC3790801.
