# Strict ex post incentive compatibility and the contraction property

In an [aggregator environment](aggregator-environments-with-strict-single-crossing.md), a social choice function $f$ satisfies *strict ex post incentive compatibility* if for all $i$, all $\theta_i \neq \theta'_i$ and all $\theta_{-i}$

$$
u_i\big(f(\theta_i, \theta_{-i}), (\theta_i, \theta_{-i})\big) > u_i\big(f(\theta'_i, \theta_{-i}), (\theta_i, \theta_{-i})\big),
$$

and it is *responsive* if for all $i$ and $\theta_i \neq \theta'_i$ there is $\theta_{-i}$ with $f(\theta_i, \theta_{-i}) \neq f(\theta'_i, \theta_{-i})$.

The aggregators satisfy the *contraction property* if for every [report profile](robust-implementation-by-iterated-deletion-of-never-best-responses.md) $\beta \neq \beta^*$ there are $i$, $\theta_i$ and $\theta'_i \in \beta_i(\theta_i)$ with $\theta'_i \neq \theta_i$ such that

$$
\operatorname{sign}(\theta_i - \theta'_i) = \operatorname{sign}\big(h_i(\theta_i, \theta_{-i}) - h_i(\theta'_i, \theta'_{-i})\big)
$$

for all $\theta_{-i}$ and all $\theta'_{-i} \in \beta_{-i}(\theta_{-i})$.

## Depends on

- [Aggregator environments with strict single crossing](aggregator-environments-with-strict-single-crossing.md)
- [Robust implementation by iterated deletion of never-best responses](robust-implementation-by-iterated-deletion-of-never-best-responses.md)

## Proof depends on

None.

## Sources

- Dirk Bergemann and Stephen Morris, "Robust Implementation in Direct Mechanisms", Review of Economic Studies 76(4) (2009), 1175–1204, doi:10.1111/j.1467-937X.2009.00553.x, Section 4, Definitions 3–5 (p. 1183), and Section 5, Definition 6 (p. 1187).
