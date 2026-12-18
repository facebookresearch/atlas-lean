# Coleman's random-placement species-area theorem

If individuals are placed independently and uniformly, the expected number of species in a sampled fraction a of the area is the sum of 1 − (1 − a) to the power of each species' abundance.

Let a region contain $S$ species with abundances $n_1, \dots, n_S \ge 1$, and let every individual be placed independently and uniformly at random. For $a \in [0, 1]$ let $S(a)$ be the number of species with at least one individual in a fixed subregion occupying a fraction $a$ of the area.

**Theorem (Coleman, 1981).** The species counts in the subregion satisfy

$$
\mathbb{E}S(a) = \sum_{i=1}^S\bigl[1 - (1 - a)^{n_i}\bigr], \qquad \operatorname{Var}S(a) = \sum_{i=1}^S (1 - a)^{n_i}\bigl[1 - (1 - a)^{n_i}\bigr].
$$

The expected curve is increasing and concave in $a$, with $\mathbb{E}S(0) = 0$ and $\mathbb{E}S(1) = S$; it provides a null model against which observed species–area relationships can be compared.

## Depends on

None.

## Proof depends on

- [Expectation of an indicator is the weight of the event](../../../../../Probability/moments/finite-probability-moments-least-squares-and-mod/expectation-indicator.md)
- [Variance of a weighted sum of independent shocks](../../../../../Economics/general-equilibrium/production-networks/network-origins-of-aggregate-fluctuations/variance-of-a-weighted-sum-of-independent-shocks.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. The random placement model of individuals in space.
2. Exact expectation and variance of species counts using independence across species.
3. Shape properties of the curve and comparison with power-law species–area relations.

## Sources

- [B. D. Coleman, *On random placement and species-area relations*, Math. Biosci. 54 (1981), 191-215](https://doi.org/10.1016/0025-5564%2881%2990086-9)
