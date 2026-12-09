# Sustained growth with endogenous production networks

Consider a [dynamic economy with endogenous production networks](dynamic-economy-with-endogenous-production-networks.md). Let $\mathcal L = \sum_{k \ge 0} \alpha^k$ be the Leontief inverse of the full countable matrix of exponents $\alpha = (\alpha_{ij})_{i, j \ge 1}$. Its entries are finite because every row sum of $\alpha$ is at most $\theta < 1$.

Suppose the log productivities are random, and satisfy *Assumption 4*: there is a constant $D > 0$ such that, for every industry $i$,

$$\lim_{t \to \infty} \frac{1}{t} \max_{S_i \subseteq N_t} a_i(S_i, t) = D \quad \text{almost surely}.$$

The draws need be neither independent nor identically distributed.

**Theorem.** For every industry $i$, the equilibrium log prices satisfy

$$\lim_{t \to \infty} \frac{-p_i(t)}{t \sum_{j \le t} \mathcal L_{ij}} = D \quad \text{almost surely},$$

and the asymptotic growth rate is

$$g^* = D \sum_{i, j \ge 1} \beta_i \mathcal L_{ij} > 0 \quad \text{almost surely}.$$

Industries choose suppliers to minimize cost, not to maximize productivity. The source shows that, with the tails of the input shares controlled by Assumption 5, an industry's cost cannot be much lower or much higher than that of a productivity-maximizing choice.

## Depends on

- [Dynamic economy with endogenous production networks](dynamic-economy-with-endogenous-production-networks.md)

## Proof depends on

- [Asymptotic growth rate and the price index](asymptotic-growth-rate-and-the-price-index.md)
- [Leontief inverse of a smaller input matrix](leontief-inverse-of-a-smaller-input-matrix.md)
- [Equilibrium prices under Cobb–Douglas technologies](../endogenous-production-networks/equilibrium-prices-under-cobb-douglas-technologies.md)

## Proof sketch

A proof must:

- define the Leontief inverse of the countable matrix $\alpha$, and its truncations to $N_t$, and show that $\sum_{j \le t} \mathcal L_{ij}$ converges to $\sum_j \mathcal L_{ij}$, with the uniform bounds from $\theta$;
- write the lower bound on $\liminf$ by comparing the equilibrium cost with the cost of the productivity-maximizing supplier set that contains $\{1, \dots, T(\epsilon)\}$, using [the Leontief inverse of a smaller input matrix](leontief-inverse-of-a-smaller-input-matrix.md) for the input matrices $\alpha(S) \le \alpha$;
- write the matching upper bound on $\limsup$;
- state the almost-sure events used, and how they combine over the countably many industries;
- pass from the industry price limits to $g^*$ through [asymptotic growth rate and the price index](asymptotic-growth-rate-and-the-price-index.md) and the weights $\beta_i / b_t$, including the interchange of the limit with the sum over $i$.

## Sources

- D. Acemoglu and P. D. Azar, "Endogenous production networks", *Econometrica* 88(1):33–82, 2020, <https://doi.org/10.3982/ECTA15899>: Section 5.1, Assumption 4, p. 54, Section 5.2, Theorem 6, p. 55, and its proof in Appendix A, pp. 74–77.
