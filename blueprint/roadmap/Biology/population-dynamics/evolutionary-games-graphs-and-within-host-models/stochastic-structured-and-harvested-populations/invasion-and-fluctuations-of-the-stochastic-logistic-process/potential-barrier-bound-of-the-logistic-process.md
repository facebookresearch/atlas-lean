# Potential barrier bound of the logistic process

This page asks whether a stochastic logistic population can reach densities above the potential barrier before it goes extinct, and so how large the rescaled process can become in the limit where the scale parameter tends to infinity.

Let $\lambda, \mu : [0,\infty) \to [0,\infty)$ be continuous per-capita birth and death rates, $\lambda$ non-increasing and $\mu$ non-decreasing with $x \mapsto \ln(\mu(x)/\lambda(x))$ increasing, and suppose there is a carrying capacity $\kappa > 0$ with $\lambda(x) > \mu(x)$ on $(0,\kappa)$, $\lambda(\kappa) = \mu(\kappa)$ and $\lambda(x) < \mu(x)$ for $x > \kappa$; in particular $\lambda(0) > \mu(0)$. For a scale parameter $n$, let $X^{(n)}$ be the birth–death chain on $\{0,1,2,\dots\}$ with rates

$$
i \to i+1 \ \text{ at rate } \ i\,\lambda(i/n), \qquad i \to i-1 \ \text{ at rate } \ i\,\mu(i/n),
$$

and let $T_m$ be its hitting time of $m$. For a sequence $\{m_n\}$ of initial sizes, let $\mathbb{P}_{m_n}$ denote probability for the chain $X^{(n)}$ started from $X^{(n)}(0) = m_n$; all limits are taken as $n \to \infty$. Define the potential $V(\iota) = \int_0^\iota \ln\frac{\mu(x)}{\lambda(x)}\,dx$, which decreases on $[0,\kappa]$ and increases afterwards, and let $\eta > \kappa$ be the potential barrier, the point with $V(\eta) = V(0) = 0$. For a real number $y$, $\lfloor y \rfloor$ is the largest integer not exceeding $y$. The rescaled process $X^{(n)}/n$ is called asymptotically stochastically bounded by a level $c$ when the probability that it reaches $c$ before extinction tends to $0$.

**Theorem.** If $\iota > \eta$ and $m_n < \nu n$ for some $\nu < \iota$, then $\mathbb{P}_{m_n}\{T_0 < T_{\lfloor \iota n \rfloor}\} \to 1$: the rescaled process $X^{(n)}/n$ is asymptotically stochastically bounded by $\eta + \varepsilon$ for every $\varepsilon > 0$.

## Expansion

The gambler's-ruin formula for birth–death chains gives

$$
\mathbb{P}_m\{T_a < T_b\} = \frac{\sum_{i=m}^{b-1} \prod_{j=1}^{i} \mu_j/\lambda_j}{\sum_{i=a}^{b-1} \prod_{j=1}^{i} \mu_j/\lambda_j},
$$

where $\lambda_j = j\,\lambda(j/n)$ and $\mu_j = j\,\mu(j/n)$ are the birth and death rates in state $j$, and $\prod_{j \le \iota n} \mu_j/\lambda_j = e^{n V(\iota) + o(n)}$. The sums are dominated by the endpoints of highest potential (a Laplace-type argument), so the process can reach exactly the densities whose potential lies below the starting potential $V(0) = 0$.

## Sources

- Todd L. Parsons, *Invasion probabilities, hitting times, and some fluctuation theory for the stochastic logistic process*, arXiv:1704.02168, Proposition 3 (Section 2). <https://doi.org/10.48550/arXiv.1704.02168> Published version: Journal of Mathematical Biology 77 (2018) 1193–1231, <https://doi.org/10.1007/s00285-018-1250-x>.
