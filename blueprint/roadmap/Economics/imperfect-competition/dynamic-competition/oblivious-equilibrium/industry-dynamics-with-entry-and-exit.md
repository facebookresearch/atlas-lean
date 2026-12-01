# Industry dynamics with entry and exit

Time is discrete, $t \in \mathbb{N}$, with discount factor $\beta \in (0, 1)$. Each incumbent firm $i$ has a quality
level $x_{it} \in \mathbb{N}$; the *industry state* $s_t$ gives, for each $x \in \mathbb{N}$, the number $s_t(x)$ of
incumbents at quality $x$, an element of $S = \{s \in \mathbb{N}^\infty : \sum_x s(x) < \infty\}$, and $s_{-i,t}$ is
the state of firm $i$'s competitors. An incumbent earns the single-period expected profit $\pi(x_{it}, s_{-i,t})$.
Each period, in this order: each incumbent observes a private sell-off value $\phi_{it} > 0$ and decides whether to
exit and how much to invest, $\iota_{it} \ge 0$, at unit cost $d$; the entrants are determined, each paying the setup
cost $\kappa$; incumbents earn profits; exiting firms receive their sell-off values and leave for good; and investment
outcomes are realized, with $x_{i,t+1} = \max(0, x_{it} + w(\iota_{it}, \zeta_{i,t+1}))$, while entrants appear at
quality $x_e$. The sell-off values are i.i.d. with finite mean and a density with support $\mathbb{R}_+$, the shocks
$\zeta_{it}$ are i.i.d. and independent of them, and the number of entrants in a period is Poisson with mean $\lambda(s_t)$,
equal to $k$ with probability $e^{-\lambda(s_t)}\lambda(s_t)^k/k!$, conditionally independent of these shocks given $s_t$.

A *strategy* $\mu = (\iota, \rho)$ consists of an investment function $\iota \colon \mathbb{N} \times S \to \mathbb{R}_+$
and an exit cutoff $\rho \colon \mathbb{N} \times S \to \mathbb{R}_+$: firm $i$ invests $\iota(x_{it}, s_{-i,t})$ and exits
exactly when $\phi_{it} \ge \rho(x_{it}, s_{-i,t})$; $M$ is the set of strategies and $\Lambda$ the set of entry rate
functions $\lambda \colon S \to \mathbb{R}_+$. For a firm that follows $\mu'$ while its competitors follow $\mu$, with
entry rate $\lambda$,

$$V(x, s \mid \mu', \mu, \lambda) = \mathbb{E}_{\mu', \mu, \lambda}\Bigl[\sum_{k = t}^{\tau_i} \beta^{k - t}\bigl(\pi(x_{ik}, s_{-i,k}) - d\,\iota_{ik}\bigr) + \beta^{\tau_i - t}\phi_{i,\tau_i} \Bigm| x_{it} = x,\ s_{-i,t} = s\Bigr],$$

where $\tau_i$ is its exit time, and $V(x, s \mid \mu, \lambda) = V(x, s \mid \mu, \mu, \lambda)$. A (symmetric, pure
strategy) *Markov perfect equilibrium* is a pair $(\mu, \lambda) \in M \times \Lambda$ with
$\sup_{\mu' \in M} V(x, s \mid \mu', \mu, \lambda) = V(x, s \mid \mu, \lambda)$ for all $x$ and $s$, and with, at every
state $s$, $\beta\,\mathbb{E}_{\mu, \lambda}[V(x_e, s_{-i,t+1} \mid \mu, \lambda) \mid s_t = s] - \kappa \le 0$ and
$\lambda(s) \ge 0$, with equality in the first whenever $\lambda(s) > 0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- G. Y. Weintraub, C. L. Benkard and B. Van Roy, "Markov perfect industry dynamics with many firms", *Econometrica* 76(6):1375–1411, 2008, <https://doi.org/10.3982/ECTA6158>, Section 3 (the model and the order of events, Sections 3.1–3.2; Assumptions 3.2.1–3.2.2 and 3.3.1 on the
  shocks and on Poisson entry; the strategies, value function and equilibrium of Section 3.4), pp. 1380–1385.
