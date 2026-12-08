# Stochastic logistic invasion probability

This page asks how likely a stochastic logistic population that starts from a fixed number of individuals is to reach a given density before it goes extinct, in the limit where the scale parameter tends to infinity.

Let $\lambda, \mu : [0,\infty) \to [0,\infty)$ be continuous per-capita birth and death rates, $\lambda$ non-increasing and $\mu$ non-decreasing with $x \mapsto \ln(\mu(x)/\lambda(x))$ increasing, and suppose there is a carrying capacity $\kappa > 0$ with $\lambda(x) > \mu(x)$ on $(0,\kappa)$, $\lambda(\kappa) = \mu(\kappa)$ and $\lambda(x) < \mu(x)$ for $x > \kappa$; in particular $\lambda(0) > \mu(0)$. For a scale parameter $n$, let $X^{(n)}$ be the birth–death chain on $\{0,1,2,\dots\}$ with rates

$$
i \to i+1 \ \text{ at rate } \ i\,\lambda(i/n), \qquad i \to i-1 \ \text{ at rate } \ i\,\mu(i/n),
$$

let $T_m$ be its hitting time of $m$, and let $\mathbb{P}_m$ denote probability for the chain started from $X^{(n)}(0) = m$. Define the potential $V(\iota) = \int_0^\iota \ln\frac{\mu(x)}{\lambda(x)}\,dx$, which decreases on $[0,\kappa]$ and increases afterwards, and let $\eta > \kappa$ be the potential barrier, the point with $V(\eta) = V(0) = 0$. For a real number $y$, $\lfloor y \rfloor$ is the largest integer not exceeding $y$.

**Theorem.** For every $0 < \iota < \eta$ and every fixed initial size $m \ge 1$,
$$
\lim_{n\to\infty} \mathbb{P}_m\{T_0 < T_{\lfloor \iota n \rfloor}\} = \Big(\frac{\mu(0)}{\lambda(0)}\Big)^m ,
$$
so the population reaches density $\iota$, even far above carrying capacity, with limiting probability $1 - (\mu(0)/\lambda(0))^m$, the survival probability of the linear branching process with rates $\lambda(0), \mu(0)$.

## Expansion

The gambler's-ruin formula for birth–death chains gives

$$
\mathbb{P}_m\{T_a < T_b\} = \frac{\sum_{i=m}^{b-1} \prod_{j=1}^{i} \mu_j/\lambda_j}{\sum_{i=a}^{b-1} \prod_{j=1}^{i} \mu_j/\lambda_j},
$$

where $\lambda_j = j\,\lambda(j/n)$ and $\mu_j = j\,\mu(j/n)$ are the birth and death rates in state $j$, and $\prod_{j \le \iota n} \mu_j/\lambda_j = e^{n V(\iota) + o(n)}$.

## Sources

- Todd L. Parsons, *Invasion probabilities, hitting times, and some fluctuation theory for the stochastic logistic process*, arXiv:1704.02168, Proposition 1 (Section 2). <https://doi.org/10.48550/arXiv.1704.02168> Published version: Journal of Mathematical Biology 77 (2018) 1193–1231, <https://doi.org/10.1007/s00285-018-1250-x>.
