# Collateral equilibria of a housing economy

Consider the economy of [Walrasian equilibrium of a housing economy](walrasian-equilibrium-of-a-housing-economy.md) with parameter $w \in (0, 18)$, as an [economy with collateralized securities](economy-with-collateralized-securities.md) with a single security

$$(A^\alpha, c) = (\alpha\, p_{1F},\ \delta_{0H}), \qquad \alpha \in [0, 4].$$

It promises the value of $\alpha$ units of date-1 food and is collateralized by one unit of date-0 housing. Normalize $p_{0F} = p_{1F} = 1$.

**Theorem.** Assume, as the source does (its footnote 8), that no consumer both buys and sells the security. Then for every $(w, \alpha)$, the economy has a unique collateral equilibrium. In every equilibrium:

- $p_{1H} = 4$, $p_{0H} \ge 5$ and $q_\alpha \ge \alpha$;
- consumer 1 never sells the security, and consumer 2 never buys it;
- if the security is traded, consumer 1 is the lender and $q_\alpha = \alpha$.

The date-0 price of housing is:

| Region | Parameters | $p_{0H}$ |
|---|---|---|
| Ia | $0 < w \le \frac{5 - \alpha}{8 - \alpha}$ | $5$ |
| IIa | $\alpha = 0$, $\frac{5}{8} < w < \frac{45}{8}$ | $5$ |
| IIc | $\alpha > 0$, $w > \frac{5 - \alpha}{8 - \alpha}$, $w < \frac{(5 - \alpha)(9 - \alpha)}{8 - \alpha}$ | $5$ |
| IIIc | $\frac{(5 - \alpha)(9 - \alpha)}{8 - \alpha} \le w \le 9 - \alpha$ | $\alpha + \frac{8 - \alpha}{9 - \alpha}\, w$ |
| IIIb | $9 - \alpha < w < 9$ | $8$ |
| IIIa | $w \ge 9$ | $\frac{8w}{9}$ |

- In region IIc, consumer 2 holds $x^2_{0H} = \bigl(w - \frac{5 - \alpha}{8 - \alpha}\bigr)/(5 - \alpha)$ units of date-0 housing and borrows against all of it.
- In region IIIc she holds all the housing, borrows against all of it, and consumes $x^2_{0F} = w/(9 - \alpha)$.
- In region IIIa the security is not traded, and $x^2_{0F} = w/9$, $q_\alpha = \alpha w/9$.

So the date-0 price of housing ranges from $5$ to values approaching $16$ as $w \to 18$, while the Walrasian price is $8$ for every $w$.

## Depends on

- [Walrasian equilibrium of a housing economy](walrasian-equilibrium-of-a-housing-economy.md)
- [Economy with collateralized securities](economy-with-collateralized-securities.md)

## Proof depends on

- [Pricing of traded collateralized securities](pricing-of-traded-collateralized-securities.md)

## Proof sketch

A proof must write out:

- the parameter-independent facts above, with the source's arguments made precise: date-1 prices and marginal utilities of income, $q_\alpha \ge \alpha$, $p_{0H} \ge 5$, and that consumer 1 is never a net borrower;
- the classification of equilibria by consumer 2's date-0 housing ($0$, interior, or all) and her borrowing ($0$, partial, or full). This includes why types with borrowing but no housing are impossible, why the type with partial borrowing and interior housing does not occur, and why the type with no borrowing and interior housing occurs only for $\alpha = 0$;
- for each remaining type, the first-order conditions on the leveraged purchase of housing and the budget equations, solved for prices and allocations.;
- the proof that the regions partition the parameter set and that the equilibrium is unique for each $(w, \alpha)$, including the boundaries.

## Sources

- J. Geanakoplos and W. R. Zame, "Collateral equilibrium, I: a basic framework", *Economic Theory* 56:443–492, 2014, <https://doi.org/10.1007/s00199-013-0797-4>: Section 5, Example 1, Table 1 and Figure 1, the equilibrium regions and their calculations, and Section 5.1, pp. 467–475.
