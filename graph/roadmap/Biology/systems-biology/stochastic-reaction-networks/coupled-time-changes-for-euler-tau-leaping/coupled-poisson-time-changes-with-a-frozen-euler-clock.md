# Coupled Poisson time changes with a frozen Euler clock have the expected absolute difference of their clocks

Let $Y_1, \ldots, Y_K$, $X$, the vectors $\nu_k \in \mathbb Z^d$, $\lambda_{k,1}$ and the filtrations $(\mathcal F^k_u)_{u \ge 0}$ be as in [Coupled Poisson time changes have the expected absolute difference of their clocks](../coupled-poisson-time-changes-expected-difference.md), so that the $Y_k$ are independent unit-rate [Poisson processes](../../../../Probability/point-processes/poisson-processes/is-poisson-process.md) with right-continuous paths. For a step $h > 0$ let $\eta(s) = h \lfloor s/h \rfloor$, and let $Z$ be a process with values in $\mathbb Z^d$ that solves

$$
Z(t) = Z(0) + \sum_{k=1}^{K} Y_k\Bigl(\int_0^t \lambda_{k,2}(Z(\eta(s)))\, ds\Bigr)\nu_k,
$$

with a deterministic initial point and bounded intensity functions $\lambda_{k,2} \colon \mathbb Z^d \to [0, \infty)$, as for an Euler tau-leap process. Write $\tau_k(t) = \int_0^t \lambda_{k,1}(X(r))\, dr$ and $\sigma_k(s) = \int_0^s \lambda_{k,2}(Z(\eta(r)))\, dr$.

**Corollary.** For every $k$ and all $t, s \ge 0$, the internal time $\sigma_k(s)$ is a [stopping time](../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md) for $(\mathcal F^k_u)_{u \ge 0}$, and

$$
E\bigl|\, Y_k(\tau_k(t)) - Y_k(\sigma_k(s)) \bigr| = E\bigl|\, \tau_k(t) - \sigma_k(s) \bigr| .
$$

## Depends on

- [Coupled Poisson time changes have the expected absolute difference of their clocks](../coupled-poisson-time-changes-expected-difference.md)
- [Poisson process](../../../../Probability/point-processes/poisson-processes/is-poisson-process.md)
- [Filtrations and stopping times](../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Proof depends on

- [Coupled Poisson time changes have the expected absolute difference of their clocks](../coupled-poisson-time-changes-expected-difference.md), for the stopping time $\tau_k(t)$.
- [Compensated Poisson martingale](../../../../Probability/point-processes/poisson-processes/poisson-martingales/compensated-poisson-martingale.md), for $u \mapsto Y_k(u) - u$ and the natural filtration of $Y_k$.
- [Conditional expectation of an independent product given a join](../../../../Probability/foundations/conditional-expectation-and-conditioning/cond-exp-mul-sup-ae-eq-of-indep.md), with second factor $1$, to pass to the filtration $(\mathcal F^k_u)_{u \ge 0}$.
- [Independent tuples on disjoint index sets](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independent-tuples-on-disjoint-index-sets.md), for the independence of $Y_k$ from $(Y_j)_{j \ne k}$.
- [Optional stopping for right-continuous martingales](../../../../Probability/martingales/stopping-times-and-martingale-problems/optional-stopping-right-continuous.md)
- [The minimum of two stopping times is a stopping time](../../../../Probability/martingales/stopping-times-and-martingale-problems/minimum-of-two-stopping-times.md)
- [The maximum of two stopping times is a stopping time](../../../../Probability/martingales/stopping-times-and-martingale-problems/maximum-of-two-stopping-times.md)

## Expansion

A good expansion adds a page for the fact that $\tau + D$ is a stopping time when $\tau$ is a stopping time and $D \ge 0$ is measurable for the σ-algebra of events before $\tau$; a page for the progressive measurability of a right-continuous adapted process; and a page for the fact that the frozen clocks $\sigma_k(nh)$, $n \ge 0$, are stopping times for $(\mathcal F^k_u)_{u \ge 0}$.

## Sources

- D. F. Anderson, A. Ganguly and T. G. Kurtz, "Error analysis of tau-leap simulation methods", *Ann. Appl. Probab.* 21 (2011), 2226–2262, <https://doi.org/10.1214/10-aap756>; read in the Institute of Mathematical Statistics' electronic reprint of the article, posted as arXiv:0909.4790v3, <https://arxiv.org/abs/0909.4790v3>, with the reprint's page numbers: the source applies (3.5) to an Euler tau-leap process in the proof of Theorem 3.2, p. 11, without showing that its internal times are stopping times. The corollary is derived here.
