# Truthful bidding is obviously dominant in clock auctions

In every [DA clock auction](deferred-acceptance-clock-auctions-and-winners-privacy.md) the truthful strategy is *obviously dominant* in the sense of Li (2017): for every deviation and every information set where it prescribes a different action, the worst payoff of truth-telling from that information set is at least the best payoff of the deviation. Consequently, if all members of any coalition switch to truthful strategies, at least one member gets a weakly higher payoff, so truthful strategies form an ex post strong Nash equilibrium.

## Proof sketch

Any deviation either exits at a price at least the value or continues at a price below it, giving a nonpositive payoff whatever the others do from that information set, while truthful play gives a nonnegative payoff. For coalitions, look at the first history at which some member deviates; switching to truth reaches that history and weakly helps that member.

## Depends on

- [Deferred-acceptance clock auctions and winners' privacy](deferred-acceptance-clock-auctions-and-winners-privacy.md)

## Proof depends on

None.

## Sources

- Paul Milgrom and Ilya Segal, "Clock Auctions and Radio Spectrum Reallocation", Journal of Political Economy 128(1) (2020), 1–31, doi:10.1086/704074, Section III, Definition 1, Proposition 1 and Corollary 1 with proofs (p. 13).
