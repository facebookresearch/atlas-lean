# The dynamic second-price auction

In [repeated licensing with learning](repeated-licensing-with-learning.md), the efficient allocation rule is ex post incentive compatible in the dynamic direct mechanism with transfers

$$
p_j^*(\theta_t) = \begin{cases} (1 - \delta)\, W_{-j}(\theta_t) & \text{if } a^*_t = j, \\ 0 & \text{otherwise.} \end{cases}
$$

## Proof sketch

These are the [dynamic pivot](../the-dynamic-pivot-dynamic-vcg-mechanism.md) transfers: allocating to $i$ reveals information only about $i$, so the others' optimal continuation value without $i$ is unchanged, $W_{-i}(\theta_{t+1} \mid i, \theta_t) = W_{-i}(\theta_t)$, and the winner's flow marginal contribution is $v_i(h_{it}) - (1 - \delta) W_{-i}(\theta_t)$, while losers' flow marginal contributions are zero.

## Depends on

- [Repeated licensing with learning](repeated-licensing-with-learning.md)

## Proof depends on

- [The dynamic pivot (dynamic VCG) mechanism](../the-dynamic-pivot-dynamic-vcg-mechanism.md)

## Sources

- Dirk Bergemann and Juuso Välimäki, "The Dynamic Pivot Mechanism", Econometrica 78(2) (2010), 771–789, doi:10.3982/ECTA7260, Section 5, equation (15) and Theorem 3 (p. 787).
