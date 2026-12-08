# Occupation measure of the transient birth–death process

**Process.** Consider the birth–death model of constitutive transcription $\varnothing \xrightarrow{\alpha} X \xrightarrow{\beta} \varnothing$ with transcription rate $\alpha > 0$ and efflux rate $\beta > 0$ (splicing, degradation or export). Its chemical master equation on $x \in \mathbb{N}_0$ is

$$\frac{dP(x; t)}{dt} = \alpha \big[P(x - 1; t) - P(x; t)\big] + \beta \big[(x + 1) P(x + 1; t) - x P(x; t)\big],$$

with $P(-1; t) = 0$. The mean $y(t)$ solves the reaction rate equation $y' = \alpha - \beta y$, so $y(t) = c\, e^{-\beta t} + \alpha / \beta$ with $c = y_0 - \alpha/\beta$. The page assumes $y_0 \ge 0$ for this initial mean.

**Fact.** If the initial law is $\mathrm{Poisson}(y_0)$, then $P(\cdot\,; t) = \mathrm{Poisson}(y(t))$ for all $t \ge 0$, i.e. the probability generating function is $G(z; t) = e^{(z - 1) y(t)}$, and $P(\cdot\,; t) \to \mathrm{Poisson}(\alpha/\beta)$ as $t \to \infty$.

**Occupation measure.** If a cell is observed at a latent process time $t$ drawn from a sampling law $f$, "a sampling distribution $f(t)$, which describes the probability of observing a cell at a particular underlying process time" (Gorin et al., "Occupation measures provide a theoretical framework for scRNA-seq", before Eq. (12)), the probability of observing $x$ molecules is the occupation measure $P(x) = \int P(x; t)\, df(t) = \mathbb{E}_f[P(x; t)]$, and its generating function is $H(z) = \mathbb{E}_f[G(z; t)]$. The page assumes that $f$ is a probability law with $t \ge 0$ almost everywhere for this occupation measure. For the uniform law $df = T^{-1} dt$ on $[0, T]$ and $u = z - 1$,

$$H(z) = \frac{1}{T} \int_0^T e^{u\, y(t)}\, dt = \frac{e^{u \alpha / \beta}}{\beta T} \Big[\mathrm{Ei}(u c) - \mathrm{Ei}\big(u c\, e^{-\beta T}\big)\Big],$$

for $u c \ne 0$, where $\mathrm{Ei}$ is the real exponential integral (principal value for positive arguments). The page assumes $T > 0$ and $z \in \mathbb{R}$ for this formula. If $u c = 0$, that is $z = 1$ or $y_0 = \alpha/\beta$ (a start from stationarity), then $y(t) \equiv \alpha/\beta$ or $u = 0$, and $H(z) = e^{u \alpha/\beta}$. If instead cells are desynchronized and $T \to \infty$, the time average converges to the stationary law (ergodic theorem): $P(x) = \lim_{T \to \infty} T^{-1} \int_0^T P(x; t)\, dt = \lim_{t \to \infty} P(x; t)$.

## Remarks

**The source's claims beyond the statement above.** Gorin et al., "Occupation measures provide a theoretical framework for scRNA-seq", after Eq. (16): "Although straightforward to evaluate, it does not appear to belong to any well-known parametric family."

The source leaves the page's assumptions implicit. For $y_0 \ge 0$ and $t \ge 0$: "where $y_0$ is the average at time $t = 0$. To simplify the analysis, we assume that the initial condition is Poisson-distributed" (after Eq. (10)). For $T > 0$: "namely $df = T^{-1} dt$, where $[0, T]$ is the process time interval observable by the sequencing process" (before Eq. (13)). For real $z$: "where *Ei* is the exponential integral [145]" (after Eq. (16)).

## Expansion

The Poisson form follows by checking that $P(x; t) = y(t)^x e^{-y(t)}/x!$ satisfies the master equation whenever $y' = \alpha - \beta y$, or equivalently that $G$ satisfies the first-order PDE $\partial_t G = (z - 1)(\alpha G - \beta \partial_z G)$. Linearity of expectation passes the sampling law through the generating function. With $y(t) = c e^{-\beta t} + \alpha/\beta$ the substitution $w = u c\, e^{-\beta t}$, $dt = -dw/(\beta w)$ turns $\int_0^T \exp(u c e^{-\beta t})\, dt$ into $\beta^{-1}\int_{u c e^{-\beta T}}^{u c} e^w w^{-1}\, dw$, which is the difference of exponential integrals. The point of the construction is that sequencing has no intrinsic clock: stationary distributions are justified only when observations are unsynchronized over a long window, while transient processes such as those used for RNA velocity require the occupation measure itself.

## Sources

- G. Gorin, M. Fang, T. Chari and L. Pachter, "RNA velocity unraveled", PLoS Computational Biology 18 (2022), e1010492, section on stochastic models and occupation measures, Eqs. (8)–(16), <https://doi.org/10.1371/journal.pcbi.1010492> (PMC9499228).
