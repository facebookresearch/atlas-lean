# Fluctuation–dissipation relation for chains with unbounded memory

**Setting.** A network of $N \ge 1$ neurons in discrete time produces spike patterns $\omega(n) \in \{0,1\}^N$; a spike train is $\omega = (\omega(n))_{n \in \mathbb{Z}}$, and $\omega^{n \to a}$ is $\omega$ with $\omega(n)$ replaced by the pattern $a$. A **chain with unbounded memory** consists of an onset $n_0 \in \mathbb{Z}$, real functions $\phi^{(sp)}(n, \omega)$ and $\delta\phi(r, \omega)$, and probability measures $\mu^{(sp)}$ and $\mu_\varepsilon$ ($\varepsilon \in \mathbb{R}$) on spike trains such that:
- $\phi^{(sp)}(n, \cdot)$ and $\delta\phi(r, \cdot)$ depend only on the train up to time $n$ (resp. $r$) and are continuous in the past: for every $\omega$ and $\eta > 0$ there is $K$ such that every $\omega'$ agreeing with $\omega$ at the times $n - K, \dots, n$ (resp. $r - K, \dots, r$) changes the value by less than $\eta$;
- $\delta\phi(r, \cdot) = 0$ for $r \le n_0$;
- $\sum_a e^{\phi^{(sp)}(n, \omega^{n \to a})} = 1$ and $\sum_a e^{\phi^{(sp)}(n, \omega^{n \to a})}\, \delta\phi(n, \omega^{n \to a}) = 0$ for all $n$ and $\omega$;
- $\phi^{(sp)}(n + s, \omega) = \phi^{(sp)}(n, \sigma^s \omega)$, where $(\sigma^s \omega)(n) = \omega(n + s)$, and $\mu^{(sp)}$ is invariant under every $\sigma^s$;
- $\mu^{(sp)}$ is the only probability measure consistent with $\phi^{(sp)}$, $\mu_0 = \mu^{(sp)}$, and $\mu_\varepsilon$ is the only probability measure consistent with $\phi_\varepsilon(n, \omega) = \phi^{(sp)}(n, \omega) + \varepsilon\,\delta\phi(n, \omega) - \log \sum_a e^{\phi^{(sp)}(n, \omega^{n \to a}) + \varepsilon\,\delta\phi(n, \omega^{n \to a})}$.

A measure $\nu$ is consistent with $\phi$ when $\int \mathbf{1}[\omega(n) = a]\, h(\omega)\, \nu(d\omega) = \int e^{\phi(n, \omega^{n \to a})}\, h(\omega)\, \nu(d\omega)$ for every $n$, pattern $a$ and measurable $h$ depending only on $\omega(k)$, $k < n$, for which both integrands are integrable.

**Theorem (linear response).** Let $t \in \mathbb{R}$, $n = \lfloor t \rfloor$, and let $f$ be a measurable real function of spike trains depending only on $\omega(n - D_f), \dots, \omega(n)$, with $f$ and every $\delta\phi(r, \cdot)$ in $L^2(\mu^{(sp)})$, $f$ integrable for every $\mu_\varepsilon$, and $n - n_0 > D_f + 1$. Then $\varepsilon \mapsto \mathbb{E}_{\mu_\varepsilon}[f]$ has derivative

$$\sum_{r = n_0 + 1}^{n} \mathcal{C}^{(sp)}\big[f,\ \delta\phi(r, \cdot)\big]$$

at $\varepsilon = 0$, where $\mathcal{C}^{(sp)}[f, g] = \mathbb{E}^{(sp)}\big[(f - \mathbb{E}^{(sp)}[f])(g - \mathbb{E}^{(sp)}[g])\big]$ is the covariance under $\mu^{(sp)}$. Moreover, for every real $S(r, \omega)$ with $S(r, \cdot) = \delta\phi(r, \cdot)$ for $r > n_0$ and $|\mathcal{C}^{(sp)}[f, S(r, \cdot)]| \le B q^{n - r}$ for all $r \le n$, for some $B \ge 0$ and $0 \le q < 1$, the sums $\sum_{r = m + 1}^{n} \mathcal{C}^{(sp)}[f, S(r, \cdot)]$ converge as $m \to -\infty$.

## Remarks

The source's claims beyond the statement above. Cessac, Ampuero and Cofré (2021), Section 3.2, after Eq. (16): "This equation expresses that the time-dependent variation in the average of an observable f is expressed, to the first order, as a time series of correlation functions, between f and the time-dependent variation of the normalized potential, computed with respect to the equilibrium distribution." Same place: "A crucial point is the convergence of the series when the initial time of perturbation, n0 tends to −∞. This holds if correlations $\mathcal{C}^{(sp)}[f(t,.),\delta\phi(r,.)]$ decay sufficiently fast, typically, exponentially." Section 2.4, Theorem 1: "A system of continuous transition probabilities on a compact space has at least one probability measure consistent with it."

## Sources

- B. Cessac, I. Ampuero, R. Cofré, "Linear response of general observables in spiking neuronal network models", Entropy 23(2) (2021) 155, Section 2 (chains with unbounded memory, normalized potentials, Theorem 1), Section 3.1 (first-order expansion) and Section 3.2 (Eq 16), Section 4 (integrate-and-fire example), <https://doi.org/10.3390/e23020155>, PMCID PMC7911777.
