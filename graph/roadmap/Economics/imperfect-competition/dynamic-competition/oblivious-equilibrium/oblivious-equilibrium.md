# Oblivious equilibrium

In an [industry with investment, entry and exit](industry-dynamics-with-entry-and-exit.md), a strategy
$\mu = (\iota, \rho)$ is *oblivious* when $\iota(x, s)$ and $\rho(x, s)$ do not depend on $s$, and an entry rate
function is oblivious when it is a constant $\lambda \ge 0$; write $\tilde M$ and $\tilde\Lambda$ for these sets. For
$\mu \in \tilde M$ let $P_\mu^k(x, x')$ be the probability that a firm in state $x$ that follows $\mu$ is still in the
industry, in state $x'$, after $k$ periods, and define the *long-run expected industry state*

$$\tilde s_{\mu, \lambda}(x) = \lambda \sum_{k \ge 0} P_\mu^k(x_e, x) \in [0, \infty].$$

As the profit function $\pi$ is defined
on $\mathbb{N} \times \mathcal{S}$, the definitions below are for pairs $(\mu, \lambda) \in \tilde M \times \tilde\Lambda$
with $\tilde s_{\mu, \lambda} \in \mathcal{S}$, that is $\sum_x \tilde s_{\mu, \lambda}(x) < \infty$: either $\lambda = 0$
or the expected lifespan $\sum_{k \ge 0} \sum_x P_\mu^k(x_e, x)$ of a firm is finite. For such a pair, the *oblivious
value function* of a firm that follows $\mu' \in \tilde M$ is

$$\tilde V(x \mid \mu', \mu, \lambda) = \mathbb{E}_{\mu'}\Bigl[\sum_{k = t}^{\tau_i} \beta^{k - t}\bigl(\pi(x_{ik}, \tilde s_{\mu, \lambda}) - d\,\iota_{ik}\bigr) + \beta^{\tau_i - t}\phi_{i,\tau_i} \Bigm| x_{it} = x\Bigr],$$

its value when its competitors' state is $\tilde s_{\mu,\lambda}$ forever, and
$\tilde V(x \mid \mu, \lambda) = \tilde V(x \mid \mu, \mu, \lambda)$. An *oblivious equilibrium* is a pair
$(\mu, \lambda) \in \tilde M \times \tilde\Lambda$ with $\tilde s_{\mu, \lambda} \in \mathcal{S}$ such that

$$\sup_{\mu' \in \tilde M} \tilde V(x \mid \mu', \mu, \lambda) = \tilde V(x \mid \mu, \lambda) \quad \text{for all } x \in \mathbb{N},$$

and $\beta\,\tilde V(x_e \mid \mu, \lambda) - \kappa \le 0$, $\lambda \ge 0$, and

$$\lambda\,\bigl(\beta\,\tilde V(x_e \mid \mu, \lambda) - \kappa\bigr) = 0.$$

## Depends on

- [Industry dynamics with entry and exit](industry-dynamics-with-entry-and-exit.md)

## Proof depends on

None.

## Sources

- G. Y. Weintraub, C. L. Benkard and B. Van Roy, "Markov perfect industry dynamics with many firms", *Econometrica* 76(6):1375–1411, 2008, <https://doi.org/10.3982/ECTA6158>, Section 4 (oblivious strategies and entry rates, the long-run expected state of Lemma 4.1, the oblivious value
  function and the definition of oblivious equilibrium with condition (4.2)), pp. 1386–1387.
