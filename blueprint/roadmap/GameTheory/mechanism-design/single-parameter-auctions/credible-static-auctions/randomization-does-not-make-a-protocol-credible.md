# Randomization does not make a protocol credible

Extend the [credible-protocol framework](credible-protocols.md) to mechanisms with chance moves, and call an auctioneer strategy safe if every observation an agent can have under it, for some realization of the auctioneer's randomization, also occurs under the rules for some realization and some types of the others. If a randomized protocol $(G, S_N)$ is credible, then every deterministic protocol $(G', S_N)$ obtained by fixing one realization of the auctioneer's randomization is credible. So credibility cannot be obtained by randomizing over protocols that are not credible.

## Depends on

- [Credible protocols](credible-protocols.md)

## Proof depends on

None.

## Expansion

The source argues that the auctioneer is indifferent between the rules of $G$ and of $G'$, and that fixing a realization shrinks the set of innocent explanations and hence of safe deviations. A good expansion defines chance moves and safety for randomized strategies precisely, proves the indifference (each realization's rule-following strategy is safe in $G$, and the rules of $G$ average them), states what is assumed about the set of realizations, and proves the inclusion of safe sets.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Section 2.3, the paragraphs after Observation 2 (p. 435).
