# Cohen-Newman cascade model of food webs and link-species scaling

In the cascade model of random food webs the expected number of links grows linearly with the number of species, and the expected fractions of top and basal species converge to (1 − e^(−c))/c.

Fix $c > 0$ and an integer $S > c$. In the cascade model species are labelled $1, \dots, S$, and for each pair $i < j$ species $j$ eats species $i$ independently with probability $c/S$; no other links occur. Let $L$ be the (random) number of links, and call a species top if it has no predator and basal if it has no prey.

**Theorem (Cohen and Newman, 1985).** The expected number of links is $\mathbb{E}L = c(S - 1)/2$, so the expected number of links per species stays bounded (link–species scaling), and the expected fractions of top species and of basal species converge as $S \to \infty$:

$$
\mathbb{E}L = \frac{c(S - 1)}{2}, \qquad \lim_{S \to \infty}\frac{\mathbb{E}[\#\text{top}]}{S} = \lim_{S \to \infty}\frac{\mathbb{E}[\#\text{basal}]}{S} = \frac{1 - e^{-c}}{c}.
$$

Indeed species $i$ is basal with probability $(1 - c/S)^{i-1}$, and summing this geometric sum and using $(1 - c/S)^S \to e^{-c}$ gives the limit; the expected fraction of isolated species tends to $e^{-c}$, and the expected numbers of food chains of each length have explicit limits.

## Depends on

None.

## Proof depends on

- [Expectation of an indicator is the weight of the event](../../../../../Probability/moments/finite-probability-moments-least-squares-and-mod/expectation-indicator.md)
- [Compound-interest limit for the exponential](../../../../../Analysis/operator-algebras/exponential-limits-and-the-lie-trotter-formula/tendsto-one-add-smul-pow.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Definition of the cascade model of random food webs.
2. Exact expectations from indicator variables and geometric sums.
3. Limits as S tends to infinity via (1 - c/S)^S -> e^{-c}, link–species scaling and chain-length statistics.

## Sources

- [J. E. Cohen and C. M. Newman, *A stochastic theory of community food webs: I. Models and aggregated data*, Proc. R. Soc. Lond. B 224 (1985), 421-448](https://doi.org/10.1098/rspb.1985.0042)
- [C. M. Newman and J. E. Cohen, *A stochastic theory of community food webs: IV. Theory of food chain lengths in large webs*, Proc. R. Soc. Lond. B 228 (1986), 355-377](https://doi.org/10.1098/rspb.1986.0059)
