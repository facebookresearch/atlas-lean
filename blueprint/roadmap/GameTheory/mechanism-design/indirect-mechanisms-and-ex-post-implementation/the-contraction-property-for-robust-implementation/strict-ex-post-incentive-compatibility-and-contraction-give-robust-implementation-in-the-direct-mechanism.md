# Strict ex post incentive compatibility and contraction give robust implementation in the direct mechanism

In an [aggregator environment](aggregator-environments-with-strict-single-crossing.md) whose utilities satisfy strict single crossing and in which every $\Theta_i$ is a compact interval, let $f$ satisfy [strict ex post incentive compatibility](strict-ex-post-incentive-compatibility-and-the-contraction-property.md) and let the aggregators satisfy the contraction property. Suppose that for each $i$ the set of pairs $(\theta_i, \theta'_i)$ with $\theta'_i \in S^{\mathcal M}_i(\theta_i)$, the [rationalizable reports](robust-implementation-by-iterated-deletion-of-never-best-responses.md) in the direct mechanism, is closed in $\Theta_i \times \Theta_i$, and that every report in $S^{\mathcal M}_i(\theta_i)$ maximizes type $\theta_i$'s expected utility under some belief that gives probability one to pairs $(\theta_{-i}, \theta'_{-i})$ with $\theta'_j \in S^{\mathcal M}_j(\theta_j)$ for all $j \neq i$, both assumed here. Then $f$ is robustly implemented by the direct mechanism.

## Proof sketch

Truthful reports survive every round, so $\beta = S^{\mathcal M}$ is a report profile; suppose $\beta \neq \beta^*$ and take $i$, $\theta_i$ and $\theta'_i \in \beta_i(\theta_i)$ given by the contraction property, say $\theta'_i < \theta_i$. The closed sets make the minimum $\delta$ of $|h_i(\theta_i, \theta_{-i}) - h_i(\theta'_i, \theta'_{-i})|$ over $\theta_{-i}$ and $\theta'_{-i} \in \beta_{-i}(\theta_{-i})$ positive. For small $\varepsilon > 0$, strict ex post incentive compatibility and continuity give an aggregator value between $h_i(\theta'_i, \theta'_{-i})$ and $h_i(\theta'_i + \varepsilon, \theta'_{-i})$ at which agent $i$ is indifferent between $f(\theta'_i, \theta'_{-i})$ and $f(\theta'_i + \varepsilon, \theta'_{-i})$, and strict single crossing then makes the report $\theta'_i + \varepsilon$ strictly better than $\theta'_i$ for type $\theta_i$ against every such pair, so $\theta'_i$ is not a best response to any belief over them.

## Depends on

- [Aggregator environments with strict single crossing](aggregator-environments-with-strict-single-crossing.md)
- [Robust implementation by iterated deletion of never-best responses](robust-implementation-by-iterated-deletion-of-never-best-responses.md)
- [Strict ex post incentive compatibility and the contraction property](strict-ex-post-incentive-compatibility-and-the-contraction-property.md)

## Proof depends on

None.

## Sources

- Dirk Bergemann and Stephen Morris, "Robust Implementation in Direct Mechanisms", Review of Economic Studies 76(4) (2009), 1175–1204, doi:10.1111/j.1467-937X.2009.00553.x, Section 4, Theorem 1 and its proof (pp. 1185–1187).
