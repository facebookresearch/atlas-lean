# Persico accuracy and information acquisition

More accurate signals are more valuable in single-crossing problems, and because first-price auctions make bidders' payoffs more sensitive to their estimates, bidders acquire more information there than in second-price auctions.

**Setting.** A family of experiments indexed by accuracy, ordered by Lehmann effectiveness, each with the monotone likelihood ratio property. In the auction application, symmetric bidders with affiliated values first choose accuracy at a cost increasing and convex in accuracy, then bid in a first-price or second-price auction; Persico's regularity conditions hold.

**Theorem (Persico 2000).**

- For every single-crossing decision problem, value is nondecreasing in accuracy:

    $$
    \rho'\ge\rho\ \Longrightarrow\ V(X_{\rho'};u,p)\ge V(X_\rho;u,p).
    $$

- In the symmetric equilibrium, the marginal value of accuracy is higher in the first-price auction than in the second-price auction, so equilibrium information acquisition is weakly greater in the first-price auction.

## Expansion

- Derive the first claim from Lehmann's comparison for monotone problems.
- Show the marginal value of accuracy is larger when the payoff is more single crossing, in the sense of steeper sensitivity to the posterior.
- Verify that the first-price bidder's interim payoff exhibits this stronger sensitivity relative to the second-price payoff under affiliation.

## Depends on

- [Monotone decision problem](monotone-decision-problem.md)

## Proof depends on

- [Lehmann effectiveness ordering of experiments](lehmann-location-effectiveness.md)

## Sources

- [Persico, N. (2000). Information Acquisition in Auctions. Econometrica 68, 135–148](https://doi.org/10.1111/1468-0262.00096)
