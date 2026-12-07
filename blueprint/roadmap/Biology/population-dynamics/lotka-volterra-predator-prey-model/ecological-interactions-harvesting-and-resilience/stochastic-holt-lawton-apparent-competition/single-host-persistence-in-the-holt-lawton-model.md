# Single-host persistence in the Holt–Lawton model

This page concerns the stochastic Holt–Lawton model with one host species and one parasitoid, with random host fitness, random attack rate and random parasitoid immigration. It asks when the host goes extinct or persists, and what mean parasitoid density the host supports at a stationary state.

**Model.** Let $x_1 \ge 0$ be the host density and $y \ge 0$ the density of the parasitoid in generation $t$. A host escapes parasitism with probability $\exp(-a_1(t) y(t))$ (Poisson attacks), where $a_1(t)$ is the attack rate; escapers produce $R_1(t)$ offspring, every parasitized host yields one parasitoid, and $I(t)$ parasitoids immigrate:

$$x_1(t+1) = R_1(t)\, x_1(t)\, e^{-a_1(t) y(t)}, \qquad y(t+1) = x_1(t)\big(1 - e^{-a_1(t) y(t)}\big) + I(t).$$

Assume (A1) the $R_1(t)$ are i.i.d. (independent and identically distributed) in $[\underline R, \bar R]$ with $\underline R > 0$; (A2) the $a_1(t)$ are i.i.d. in $[\underline a, \bar a]$ with $\underline a > 0$; (A3) the $I(t)$ are i.i.d. in $[\underline I, \bar I]$ with $\underline I > 0$. Here $\underline R, \bar R$, $\underline a, \bar a$ and $\underline I, \bar I$ are the lower and upper bounds of these ranges. This is the case $k = 1$ (one host species) of the Holt–Lawton model with $k$ host species.

**Notation.** $\mathbb{E}[\cdot]$ is the expectation (mean); because of (A1)–(A3), $\mathbb{E}[\ln R_1(t)]$, $\mathbb{E}[a_1(t)]$ and $\mathbb{E}[I(t)]$ do not depend on $t$. $P[\cdot]$ is the probability of the event in the brackets; it is a different symbol from $P_1^*$. "Almost surely" (a.s.) means with probability one. For a sequence $s_t$, $\limsup_{t \to \infty} s_t$ is its limit superior, $\lim_{T \to \infty} \sup_{t \ge T} s_t$: the largest value that $s_t$ comes arbitrarily close to for arbitrarily large $t$. For a finite set $A$, $\#A$ is the number of elements of $A$. The states $Z(t) = (x_1(t), y(t))$ form a Markov chain, and there is a compact set $\mathcal{S} \subset [0,\infty) \times [\underline I, \infty)$ that contains $Z(t)$ for all $t \ge 4$ and every nonnegative initial condition. An invariant probability measure is a Borel probability measure $\mu$ on $\mathcal{S}$ with $\int h(z)\,\mu(dz) = \int \mathbb{E}[h(Z(1)) \mid Z(0) = z]\,\mu(dz)$ for every continuous function $h : \mathcal{S} \to \mathbb{R}$. It is supported on $(0,\infty)^2$ when it gives the set $(0,\infty)^2$ probability one, and $\int y\,\mu(dx, dy)$ is the integral of the parasitoid density $y$ over the states $(x, y)$ under $\mu$. $P_1^*$ is the mean parasitoid density at a stationary state with the host present, that is $\int y\,\mu(dx, dy)$ for an invariant probability measure $\mu$ supported on $(0,\infty)^2$. $\alpha$ and $\beta$ are positive constants, and $\delta$ is a positive host-density threshold.

**Theorem.** Let $k = 1$, $x_1(0) > 0$ and $y(0) \ge 0$. (1) If $\mathbb{E}[\ln R_1(t)] < \mathbb{E}[a_1(t)]\,\mathbb{E}[I(t)]$, then $\limsup_{t \to \infty} \frac1t \ln x_1(t) < 0$ almost surely: the host goes extinct exponentially fast. (2) If $\mathbb{E}[\ln R_1(t)] > \mathbb{E}[a_1(t)]\,\mathbb{E}[I(t)]$, the host persists stochastically: there are $\alpha, \beta > 0$ such that for every $\delta > 0$
$$\limsup_{t\to\infty} P[x_1(t) \le \delta] \le \alpha\delta^\beta, \qquad \limsup_{t \to \infty} \frac{\#\{1 \le s \le t : x_1(s) \le \delta\}}{t} \le \alpha\delta^\beta \ \text{ a.s.}$$
Moreover every invariant probability measure $\mu$ supported on $(0,\infty)^2$ has mean parasitoid density
$$P_1^* := \int y \, \mu(dx, dy) = \frac{\mathbb{E}[\ln R_1(t)]}{\mathbb{E}[a_1(t)]}.$$

## Expansion

The quantity $\mathbb{E}[\ln R_1] - \mathbb{E}[a_1]\mathbb{E}[I]$ is the host's long-run per-capita growth rate when rare: with the host absent, the parasitoid density is just the immigration $I(t)$, and the host's log-growth per generation is $\ln R_1(t) - a_1(t) I(t)$, with $a_1(t)$ and $I(t)$ independent. Persistence and extinction then follow from the Benaïm–Schreiber theory of stochastic persistence for random difference equations, using these external Lyapunov exponents. At any stationary state with the host present its realized growth rate averages to zero, $\mathbb{E}[\ln R_1] - \mathbb{E}[a_1]\int y\,d\mu = 0$, which gives the formula for $P_1^*$: the long-term average parasitoid density is proportional to the long-term average log host growth rate, as Holt and Lawton conjectured.

## Sources

- S. J. Schreiber, "The $P^*$ rule in the stochastic Holt–Lawton model of apparent competition", arXiv:2007.01953 (2020), Theorem 3.1 (Section 3), <https://doi.org/10.48550/arXiv.2007.01953>.
