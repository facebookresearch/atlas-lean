# The New Keynesian model as a pair of beauty contests

In the [New Keynesian economy without common knowledge](new-keynesian-economy-without-common-knowledge.md), log-linearized around the zero-inflation steady state with $\beta R = 1$, write every variable as a
log-deviation from its steady-state value, let $r_t = R_{t-1} - \pi_t$ be the real rate between $t - 1$ and $t$, $mc_t$ real marginal cost, and $\bar E^c_t$ and $\bar E^f_t$ the average expectations of
consumers and of firms at $t$. Let $\varkappa = (1 - \theta)(1 - \beta\theta)/\theta$.

**Proposition 1 (beauty contests).** In any equilibrium, whatever the degree of higher-order uncertainty:

1. aggregate spending satisfies

    $$c_t = -\sigma\sum_{k\ge1}\beta^{k-1}\bar E^c_t[r_{t+k}] + \frac{1 - \beta}{\beta}\sum_{k\ge1}\beta^k\bar E^c_t[c_{t+k}] ;$$

2. inflation satisfies

    $$\pi_t = \varkappa\Bigl\{mc_t + \sum_{k\ge1}(\beta\theta)^k\bar E^f_t[mc_{t+k}]\Bigr\} + \frac{1 - \theta}{\theta}\sum_{k\ge1}(\beta\theta)^k\bar E^f_t[\pi_{t+k}] + \varkappa\mu_t ;$$

3. $mc_t = (\epsilon + 1/\sigma)y_t$ and $y_t = c_t$.

*Planned proof.* The source states that condition (5) "follows from log-linearizing the individual consumption functions, aggregating them, and using market clearing in the product, labor, and debt markets", and that condition (6) "follows from the optimal price-resetting behavior of the firms"; it does not write the derivations out. The proof remains to be written.

The source states that these conditions hold regardless of the information structure, and interprets them as two beauty contests, one among consumers and
one among firms. Its discussion of partial- and general-equilibrium effects is not stated here.

## Depends on

- [New Keynesian economy without common knowledge](new-keynesian-economy-without-common-knowledge.md)

## Proof depends on

None.

## Sources

- G.-M. Angeletos and C. Lian, "Forward guidance without common knowledge", *American Economic Review* 108(9):2477–2512, 2018, <https://doi.org/10.1257/aer.20161996>, Section III, Proposition 1 with equations (5)–(6) and the paragraphs after it (pp.2485–2487).
