# Anderson-Renault Bertrand-Chamberlin-Diamond

With finitely many firms, sequential search and log-concave match values, the symmetric search equilibrium price rises with the search cost, approaches the full-information price as search becomes free, and approaches the Diamond monopoly price as product diversity vanishes.

**Setting.** $n\ge 2$ firms with constant marginal cost $c$. A consumer's match value at firm $i$ is $\mu\xi_i$ with $\mu>0$ measuring product diversity and $\xi_i$ i.i.d. with a positive log-concave density on a bounded interval. Consumers know the price distribution but not matches; the first visit is free and each further visit costs $s>0$. Consumers have a common gross valuation large enough that the market is covered.

**Theorem (Anderson and Renault 1999).** For each $(n,\mu,s)$ there is a unique symmetric equilibrium price $p^*(n,\mu,s)$, and:

- $p^*$ is nondecreasing in $s$;
- as $s\to 0$, $p^*$ converges to the full-information symmetric equilibrium price with $n$ firms;
- as $\mu\to 0$ with $s>0$ fixed, $p^*$ converges to the monopoly price, the Diamond outcome.

## Depends on

- [Wolinsky monopolistic competition from search](wolinsky-differentiated-search.md)

## Proof depends on

- [Wolinsky monopolistic competition from search](wolinsky-differentiated-search.md)
- [Pandora sequential search problem](pandora-sequential-search-problem.md)

## Expansion

- Consumers use a reservation match $\hat x(\mu,s)$ from the Pandora rule; a deviating firm faces fresh visitors who buy if their match clears the threshold and returning visitors who buy if it beats all others sampled.
- Log-concavity makes deviation demand log-concave in price, giving a unique best response and a unique symmetric equilibrium characterized by the first-order condition.
- Comparative statics follow from monotonicity of $\hat x$ in $s$ and of the inverse hazard rate.
- When $\mu\to 0$ matches carry no information, nobody searches beyond the first firm, and the Diamond argument drives price to the monopoly level.

## Sources

- Simon P. Anderson and Regis Renault, Pricing, product diversity, and search costs: a Bertrand-Chamberlin-Diamond model, RAND Journal of Economics 30(4) (1999), 719-735: [doi:10.2307/2556072](https://doi.org/10.2307/2556072)
