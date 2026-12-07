# Maximum recorded rate of a paralyzable counter

In the paralyzable dead-time model the recorded rate $m = n e^{-n\tau}$ peaks at $1/(e\tau)$ when $n = 1/\tau$, takes every smaller positive value at exactly two true rates, and never exceeds the non-paralyzable rate.

Let $\tau > 0$. In a paralyzable counter every arriving event, recorded or not, restarts a dead interval of length $\tau$, so an event of a steady Poisson stream of true rate $n \ge 0$ is recorded exactly when no other event arrived in the preceding time $\tau$. The recorded rate is

$$
m_p(n) = n\, e^{-n\tau}.
$$

**Theorem.** For $\tau > 0$:

1. $m_p$ is strictly increasing on $[0, 1/\tau]$ and strictly decreasing on $[1/\tau, \infty)$, with maximum $m_p(1/\tau) = 1/(e\tau)$ and $m_p(n) \to 0$ as $n \to \infty$;
2. every $0 < m < 1/(e\tau)$ is the recorded rate of exactly two true rates, one in $(0, 1/\tau)$ and one in $(1/\tau, \infty)$; $m = 1/(e\tau)$ only of $n = 1/\tau$; and no larger $m$ is attained;
3. for every $n \ge 0$, $m_p(n) \le n/(1 + n\tau)$, the [non-paralyzable recorded rate](non-paralyzable-dead-time-correction.md), with equality only at $n = 0$.

Part 2 is why a single recorded paralyzable rate does not determine the true rate without an independent indication of which branch applies.

## Depends on

- [Non-paralyzable dead-time correction](non-paralyzable-dead-time-correction.md)

## Proof depends on

- [Non-paralyzable dead-time correction](non-paralyzable-dead-time-correction.md)

## Expansion

$m_p'(n) = (1 - n\tau)e^{-n\tau}$ is positive below $1/\tau$ and negative above, which gives part 1; part 2 follows from part 1 by the intermediate value theorem on each monotone branch, with $m_p(0) = 0$ and the limit $0$ at infinity. Part 3 is $e^{n\tau} \ge 1 + n\tau$, strict for $n\tau \ne 0$. The rate formula is the probability $e^{-n\tau}$ that a Poisson stream has no event in an interval of length $\tau$, multiplied by the arrival rate.

## Sources

- B. Almutairi, S. Alam, T. Akyurek, C. S. Goodwin and S. Usman, *Experimental evaluation of the deadtime phenomenon for GM detector: deadtime dependence on operating voltages*, Scientific Reports 10, 19955 (2020), [doi:10.1038/s41598-020-75310-3](https://doi.org/10.1038/s41598-020-75310-3), Eq. (1) (the paralyzing model $m = n e^{-n\tau}$) and Eq. (2) (the non-paralyzing model $m = n/(1 + n\tau)$).
- Y. Chen and M. Mecklenburg, *An Improved Paralyzable Detector Model*, arXiv preprint (2026), [arXiv:2603.23540v2](https://arxiv.org/abs/2603.23540v2), Eq. (2) and the discussion of the maximum of the paralyzable output rate.
