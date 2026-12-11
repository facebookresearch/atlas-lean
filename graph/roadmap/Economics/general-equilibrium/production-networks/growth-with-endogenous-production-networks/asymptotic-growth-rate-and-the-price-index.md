# Asymptotic growth rate and the price index

**Theorem.** In a [dynamic economy with endogenous production networks](dynamic-economy-with-endogenous-production-networks.md), nominal GDP satisfies $\log Y^N(t)/t \to 0$, and the asymptotic growth rate $g^*$ exists if and only if $\lim_{t \to \infty} -\pi(t)/t$ exists. In that case

$$g^* = \lim_{t \to \infty} \frac{-\pi(t)}{t}.$$

**Proof.** Fix $t$ and the equilibrium of the time-$t$ economy, with revenues $R_i = P_i Y_i$.

*Household income.* Some $\beta_i$ with $i \le t$ is positive, because $b_t > 0$. So the household's Cobb–Douglas utility strictly increases in that good, and its budget binds:

$$Y^N(t) = \sum_{i \le t} P_i C_i = 1 + \sum_{i \le t} \lambda_i \frac{\mu_i}{1 + \mu_i} R_i.$$

Since revenues are nonnegative, $Y^N(t) \ge 1$.

*Labor costs.* Fix $i$ with $Y_i > 0$, and write $\sigma_i = \sum_{j \in S_i} \alpha_{ij} \le \theta$ for its chosen suppliers.

- As in the proof of the [unit cost of a Cobb–Douglas technology](../endogenous-production-networks/unit-cost-of-a-cobb-douglas-technology.md), industry $i$'s technology is a Cobb–Douglas function of labor (exponent $1 - \sigma_i$) and its inputs, with exponents summing to $1$.
- By constant returns to scale, its least cost of output $Y_i$ is $K_i Y_i$, and its equilibrium plan attains it.
- By the [unique cost-minimizing Cobb–Douglas bundle](../endogenous-production-networks/unique-cost-minimizing-cobb-douglas-bundle.md), $L_i = (1 - \sigma_i) K_i Y_i$.
- Contestability gives $R_i = (1 + \mu_i) K_i Y_i$, so $R_i = (1 + \mu_i) L_i / (1 - \sigma_i)$. This also holds when $Y_i = 0$.

*Bound.* Using $\lambda_i \le 1$, $\mu_i \le \mu_0$, $\sigma_i \le \theta$ and labor market clearing $\sum_i L_i = 1$,

$$Y^N(t) \le 1 + \sum_{i \le t} \frac{\mu_i}{1 + \mu_i} \cdot \frac{(1 + \mu_i) L_i}{1 - \sigma_i} \le 1 + \frac{\mu_0}{1 - \theta} \sum_{i \le t} L_i = 1 + \frac{\mu_0}{1 - \theta}.$$

So $0 \le \log Y^N(t) \le \log\bigl(1 + \mu_0/(1 - \theta)\bigr)$, and $\log Y^N(t)/t \to 0$. Finally, $\log Y(t) = \log Y^N(t) - \pi(t)$ by the definition of real GDP. ∎

## Depends on

- [Dynamic economy with endogenous production networks](dynamic-economy-with-endogenous-production-networks.md)

## Proof depends on

- [Unit cost of a Cobb–Douglas technology](../endogenous-production-networks/unit-cost-of-a-cobb-douglas-technology.md)
- [Unique cost-minimizing Cobb–Douglas bundle](../endogenous-production-networks/unique-cost-minimizing-cobb-douglas-bundle.md)

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 5.1, Lemma 3 and equation (14), p. 54, and the proof of Lemma 3 in Appendix A, pp. 73–74.
