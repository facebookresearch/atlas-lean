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

*Planned proof.* The source argues by the following steps, which it describes but does not write out; the proof remains to be written.

- *Consumption.* Log-linearize each consumer's consumption function, aggregate across consumers, and use market clearing in the product, labor and debt
    markets, which gives part 1.

- *Prices.* Log-linearize the reset price of a firm that may adjust, as the expected discounted sum of future marginal costs and markups over the
    spell in which it keeps that price, and aggregate across firms; iterating the price index gives part 2.

- *Marginal cost.* Labor-market clearing with linear technology and the consumers' labor supply give part 3.

The source states that these conditions hold regardless of the information structure, and interprets them as two beauty contests, one among consumers and
one among firms. Its discussion of partial- and general-equilibrium effects is not stated here.

## Depends on

- [New Keynesian economy without common knowledge](new-keynesian-economy-without-common-knowledge.md)

## Proof depends on

None.

## Sources

- G.-M. Angeletos and C. Lian, "Forward guidance without common knowledge", *American Economic Review* 108(9):2477–2512, 2018, <https://doi.org/10.1257/aer.20161996>, Section III, Proposition 1 with equations (5)–(6) and the paragraphs after it (pp.2485–2487).
