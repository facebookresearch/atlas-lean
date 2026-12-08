# The contraction property for linear aggregators

In an [aggregator environment](aggregator-environments-with-strict-single-crossing.md) with linear aggregators in which every $\Theta_i$ is a compact interval of positive length, the aggregators satisfy the [contraction property](strict-ex-post-incentive-compatibility-and-the-contraction-property.md) if and only if for every nonzero $c \in \mathbb{R}^I_+$ there is $i$ with

$$
c_i > \sum_{j \neq i} |\gamma_{ij}|\, c_j.
$$

## Proof sketch

If $c \ne 0$ satisfies $c_i \le \sum_{j \neq i} |\gamma_{ij}| c_j$ for all $i$, take $\varepsilon > 0$ small and $\beta_i(\theta_i)$ the set of $\theta'_i \in \Theta_i$ with $|\theta'_i - \theta_i| \le \varepsilon c_i$. For any $i$, $\theta_i$ and $\theta'_i \in \beta_i(\theta_i)$ above $\theta_i$, take each other agent's type at the midpoint of $\Theta_j$ and his misreport $\theta'_j = \theta_j \mp \varepsilon c_j$, with the sign chosen so that $\gamma_{ij}(\theta_j - \theta'_j) = \varepsilon |\gamma_{ij}| c_j$; then $\theta_i - \theta'_i < 0$ while $h_i(\theta_i, \theta_{-i}) - h_i(\theta'_i, \theta'_{-i})$ $\ge -\varepsilon c_i + \varepsilon \sum_{j \neq i} |\gamma_{ij}| c_j$ $\ge 0$, and symmetrically for misreports below $\theta_i$, so the contraction property fails at $\beta$. Conversely, for $\beta \neq \beta^*$ let $c_j$ be the supremum of $|\theta'_j - \theta_j|$ over $\theta_j$ and $\theta'_j \in \beta_j(\theta_j)$, pick $i$ with $c_i > \sum_{j \neq i} |\gamma_{ij}| c_j$ and a pair with $|\theta'_i - \theta_i| > \sum_{j \neq i} |\gamma_{ij}| c_j$; then the sign of $h_i(\theta_i, \theta_{-i}) - h_i(\theta'_i, \theta'_{-i})$ is that of $\theta_i - \theta'_i$ for every $\theta_{-i}$ and $\theta'_{-i} \in \beta_{-i}(\theta_{-i})$.

## Depends on

- [Aggregator environments with strict single crossing](aggregator-environments-with-strict-single-crossing.md)
- [Strict ex post incentive compatibility and the contraction property](strict-ex-post-incentive-compatibility-and-the-contraction-property.md)

## Proof depends on

None.

## Sources

- Dirk Bergemann and Stephen Morris, "Robust Implementation in Direct Mechanisms", Review of Economic Studies 76(4) (2009), 1175–1204, doi:10.1111/j.1467-937X.2009.00553.x, Section 6, Lemma 1 (p. 1191); proof in Appendix A (pp. 1200–1201).
