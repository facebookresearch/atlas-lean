# Occupation measure of the transient birth–death process

**Process.** Consider the birth–death model of constitutive transcription $\varnothing \xrightarrow{\alpha} X \xrightarrow{\beta} \varnothing$ with transcription rate $\alpha > 0$ and efflux rate $\beta > 0$ (splicing, degradation or export). Its chemical master equation on $x \in \mathbb{N}_0$ is

$$\frac{dP(x; t)}{dt} = \alpha \big[P(x - 1; t) - P(x; t)\big] + \beta \big[(x + 1) P(x + 1; t) - x P(x; t)\big],$$

with $P(-1; t) = 0$. The function $y(t) = c\, e^{-\beta t} + \alpha / \beta$, with $c = y_0 - \alpha/\beta$, solves the reaction rate equation $y' = \alpha - \beta y$ with $y(0) = y_0$. The page assumes $y_0 \ge 0$ for this initial value, and $z \in \mathbb{R}$ for every generating function below.

**Fact.** The curve $t \mapsto \mathrm{Poisson}(y(t))$ satisfies the master equation for $t \ge 0$, with derivatives taken within $[0, \infty)$, and it is the only family of probability laws on $\mathbb{N}_0$, indexed by $t \ge 0$, that starts from $\mathrm{Poisson}(y_0)$ and satisfies the master equation in this sense. So if the initial law is $\mathrm{Poisson}(y_0)$, then $P(\cdot\,; t) = \mathrm{Poisson}(y(t))$ for all $t \ge 0$, i.e. the probability generating function is $G(z; t) = e^{(z - 1) y(t)}$, and $P(\cdot\,; t) \to \mathrm{Poisson}(\alpha/\beta)$ as $t \to \infty$.

**Occupation measure.** If a cell is observed at a latent process time $t$ drawn from a sampling law $f$, "a sampling distribution $f(t)$, which describes the probability of observing a cell at a particular underlying process time" (Gorin et al., *RNA velocity unraveled*, section "Occupation measures provide a theoretical framework for scRNA-seq", before Eq. (12)), the probability of observing $x$ molecules is the occupation measure $P(x) = \int P(x; t)\, df(t) = \mathbb{E}_f[P(x; t)]$, and its generating function is $H(z) = \mathbb{E}_f[G(z; t)]$. The page assumes that $f$ is a probability law with $t \ge 0$ almost everywhere for this occupation measure. For the uniform law $df = T^{-1} dt$ on $[0, T]$ and $u = z - 1$,

$$H(z) = \frac{1}{T} \int_0^T e^{u\, y(t)}\, dt = \frac{e^{u \alpha / \beta}}{\beta T} \Big[\mathrm{Ei}(u c) - \mathrm{Ei}\big(u c\, e^{-\beta T}\big)\Big],$$

for $u c \ne 0$, where $\mathrm{Ei}$ is the real exponential integral (principal value for positive arguments). The page assumes $T > 0$ for this formula. If $u c = 0$, that is $z = 1$ or $y_0 = \alpha/\beta$ (a start from stationarity), then $y(t) \equiv \alpha/\beta$ or $u = 0$, and $H(z) = e^{u \alpha/\beta}$. If instead cells are desynchronized and $T \to \infty$, the time-averaged state probabilities converge to the stationary law: $P(x) = \lim_{T \to \infty} T^{-1} \int_0^T P(x; t)\, dt = \lim_{t \to \infty} P(x; t)$.

## Proof

For $t\ge 0$ the mean $y(t)$ is a convex combination of $y_0$ and $\alpha/\beta$. Differentiating the Poisson masses as an exponential times a polynomial verifies the forward equations even when $y_0=0$, without dividing by the mean. To prove uniqueness, subtract this Poisson curve from any other probability solution with the same initial law, then add the known immigration–death solution started from count zero. The result is a bounded, possibly signed solution with point-mass initial data. Uniqueness for that initial condition forces the difference to vanish.

The bound on the mean gives a summable factorial bound on the absolute generating-series terms, uniformly over nonnegative process times. This allows integration against any observation-time probability measure, including measures with atoms, for every real $z$. For uniform observation, the real exponential integral has derivative $e^x/x$ on both sides of zero, so the chain rule evaluates the integral when $u c\ne 0$. If $u c=0$, the integrand is constant instead. Finally, rescale $[0,T]$ to $[0,1]$: for each positive rescaled time the state mass tends to its stationary value, and it is bounded by one. Dominated convergence gives the time-average limit; no sample-path ergodic theorem is needed.

## Remarks

**The source's claims beyond the statement above.** Gorin et al., *RNA velocity unraveled*, section "Occupation measures provide a theoretical framework for scRNA-seq", after Eq. (16): "Although straightforward to evaluate, it does not appear to belong to any well-known parametric family."

## Sources

- G. Gorin, M. Fang, T. Chari and L. Pachter, "RNA velocity unraveled", PLoS Computational Biology 18 (2022), e1010492, section on stochastic models and occupation measures, Eqs. (8)–(16), <https://doi.org/10.1371/journal.pcbi.1010492> (PMC9499228).
