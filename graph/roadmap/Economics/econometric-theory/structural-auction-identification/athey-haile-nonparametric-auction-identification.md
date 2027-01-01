# Athey–Haile nonparametric identification of auction models

**Theorem (Athey and Haile; Guerre, Perrigne and Vuong).** Consider the standard auction model with $n \ge 2$ known risk-neutral bidders. When values are private, bidders in the second-price auction bid their values, and in the ascending auction, whose clock starts below all possible values, they drop out at their values. In the common-value models of item 5 bidders do not observe their values, and prices come from equilibrium bids and exits. Break ties uniformly among the bidders tied at the winning bid or exit price, with that bid or exit price as the price in a tie; in the truthful second-price and ascending auctions with private values these are the tied values.

1. **Ascending and second-price auctions, symmetric IPV.** In the symmetric independent private values model, the value distribution $F_V$ is identified from the distribution $G_{k:n}$ of any single order statistic $V_{(k:n)}$, $1 \le k \le n$. In particular, it is identified from the distribution of transaction prices $V_{(n-1:n)}$, because

    $$
    G_{n-1:n}(v) = \varphi_n\big(F_V(v)\big), \qquad \varphi_n(s) = n s^{n-1} - (n-1) s^{n},
    $$

    and $\varphi_n$ is a strictly increasing bijection of $[0,1]$, so $F_V = \varphi_n^{-1} \circ G_{n-1:n}$.

2. **First-price auctions, symmetric IPV (Guerre, Perrigne and Vuong).** In the symmetric independent private values model with all bids observed, assume that bids come from the symmetric strictly increasing equilibrium, and let $G$ be the distribution function of equilibrium bids and $g = G'$ its density. Then $F_V$ is identified, since for a continuously differentiable strictly increasing equilibrium bidding strategy on $(\underline{v}, \overline{v}]$, each bid $b$ in the interior of the bid support is placed by the value

    $$
    \xi(b) = b + \frac{G(b)}{(n-1)\,g(b)},
    $$

    and $F_V(\xi(b)) = G(b)$.

3. **Testable restriction.** If the value distribution does not depend on the number of bidders, then the distributions $F_V$ recovered by item 1 from transaction prices of auctions with different numbers of bidders $n \ne n'$ must coincide; this provides a nonparametric test of the symmetric IPV model with exogenous participation.

4. **Ascending and second-price auctions, asymmetric IPV.** In the independent private values model with possibly different continuous value distributions $F_1, \dots, F_n$ sharing a common support, every bidder's marginal distribution $F_i$ is nonparametrically identified from the joint distribution of the transaction price and the identity of the winner.

5. **Non-identification from the transaction price.** In ascending and second-price auctions, the affiliated private values model and common-value models are not nonparametrically identified from the distribution of the transaction price alone: distinct primitives in these classes generate the same price distribution.

## Depends on

- [Standard auction econometric model](standard-auction-econometric-model.md)
- [Distribution function of an order statistic](../../../Probability/distributions/continuous/beta-laws-and-order-statistics/measure-real-order-statistic-le.md)

## Proof depends on

- [Truthful bidding is dominant](../../../GameTheory/mechanism-design/single-parameter-auctions/utility-update-le.md)
- [Ascending auction dominance of truthful dropout](../../../GameTheory/mechanism-design/single-parameter-auctions/ascending-auction-dominance-of-truthful-dropout.md)
- [Symmetric first-price auction equilibrium](../../../GameTheory/mechanism-design/single-parameter-auctions/symmetric-first-price-auction-equilibrium.md)

## Expansion

- **Order statistic distributions.** For independent and identically distributed values with continuous distribution $F$, the distribution function of an order statistic gives $\Pr(V_{(k:n)} \le v) = \sum_{i=k}^{n}\binom{n}{i}F(v)^{i}(1 - F(v))^{n-i}$, which is a strictly increasing continuous function of $F(v)$ on $[0,1]$ with value $0$ at $0$ and $1$ at $1$ (its derivative is a positive multiple of $s^{k-1}(1-s)^{n-k}$). For $k = n - 1$ this reduces to $\varphi_n(s) = ns^{n-1} - (n-1)s^n$ with $\varphi_n'(s) = n(n-1)s^{n-2}(1-s)$.
- **Equilibrium prices.** In the sealed second-price auction, which has no reserve price here, bidding one's value is weakly dominant: whatever the sign of the bids, the bidder wins when the highest rival bid is below the value and then pays that rival bid, and a bid other than the value strictly lowers the bidder's payoff only when it wins at a price above the value or loses at a price below it. The linked theorem on truthful bidding has a reserve price; its case of reserve zero is not the same auction when values can be negative, because negative bids then need not sell; in the ascending auction, dropping out at one's value is weakly dominant by the ascending-auction dominance theorem. In both, the observed transaction price is $V_{(n-1:n)}$; invert the order-statistic map pointwise to obtain $F_V$.
- **First-price equilibrium.** Use the symmetric increasing equilibrium $\beta$ of the first-price auction, which satisfies the first-order condition $v - \beta(v) = F_V(v)\beta'(v) / ((n-1) f_V(v))$ and is strictly increasing and differentiable.
- **Inverse bid function.** Since $G(b) = F_V(\beta^{-1}(b))$ and $g(b) = f_V(\beta^{-1}(b)) / \beta'(\beta^{-1}(b))$, the first-order condition becomes $\beta^{-1}(b) = b + G(b)/((n-1)g(b))$, so the observable bid distribution determines $\beta^{-1}$ and hence $F_V(v) = G(\beta(v))$.
- **Test across $n$.** Under independence of $F_V$ from $n$, apply item 1 separately for each observed number of bidders; distinct recovered distributions reject the model.
- **Asymmetric IPV.** The observables give $\Pr(V_{(n-1:n)} \le v,\ \text{winner} = i)$ for each $i$; a competing-risks argument for independent variables, identifying the marginals from the joint law of the second-highest value and the identity of the highest, recovers each $F_i$.
- **Non-identification.** For affiliated private values, exhibit two distinct affiliated joint distributions of values that induce the same law of $V_{(n-1:n)}$; for common values, exhibit two distinct models whose equilibrium transaction prices have the same law.
- **Intended sub-pages.** *Identification of symmetric IPV from one order statistic* (item 1), *Guerre–Perrigne–Vuong first-price identification* (item 2), *Test of symmetric IPV across numbers of bidders* (item 3), *Identification of asymmetric IPV from the price and the winner's identity* (item 4), and *Non-identification of affiliated and common-value models from the price* (item 5).

## Remarks

- Athey and Haile also treat partial observation of bids and further asymmetric, affiliated and common-value settings.

## Sources

- Susan Athey and Philip A. Haile, *Identification of Standard Auction Models*, *Econometrica* 70(6):2107–2140, 2002, [doi:10.1111/1468-0262.00371](https://doi.org/10.1111/1468-0262.00371).
- Emmanuel Guerre, Isabelle Perrigne and Quang Vuong, *Optimal Nonparametric Estimation of First-Price Auctions*, *Econometrica* 68(3):525–574, 2000, [doi:10.1111/1468-0262.00123](https://doi.org/10.1111/1468-0262.00123).
