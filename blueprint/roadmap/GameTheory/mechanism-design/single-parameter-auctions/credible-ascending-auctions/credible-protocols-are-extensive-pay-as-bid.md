# Credible protocols are extensive pay-as-bid

In the auction setting of the [credible-protocol framework](../credible-static-auctions/credible-protocols.md), let $(G, S_N)$ be credible. Suppose that with positive probability bidder $i$ is called to play at an information set $I_i$, takes an action $a$, and wins without being called to play again. Then, conditional on that event, there is a price $t_i(I_i, a)$ that $i$ pays with probability one. So in every credible auction a bidder who may win without being asked again knows what he will pay, as in first-price and ascending auctions. The converse fails: a static pay-as-bid auction that gives the object to the second-highest bidder is not credible, since the auctioneer can safely give the object to the highest bidder at his own bid.

## Proof sketch

Suppose that, conditional on the event, $i$ pays two distinct prices $t_i < t'_i$ each with positive probability. Let the auctioneer follow the rules except that, at terminal histories in the event where $i$ is meant to pay $t_i$, she ends with $i$ winning and paying $t'_i$. Bidder $i$'s messages and replies are unchanged, since he is not called again, and his final observation, winning and paying $t'_i$, is what he observes under the rules at some profile of the others in the event; every other bidder observes the same as under the rules. So the deviation is safe, and it raises revenue with positive probability and never lowers it, contradicting credibility. For the converse, the deviation hands the object to the highest bidder at his bid: he observes a win at his bid, which happens under the rules when another bidder bids more, the former winner observes a loss, which happens under the rules when he bids more than everyone else, and revenue rises whenever the two highest bids differ.

## Depends on

- [Credible protocols](../credible-static-auctions/credible-protocols.md)

## Proof depends on

None.

## Sources

- Mohammad Akbarpour and Shengwu Li, "Credible Auctions: A Trilemma", Econometrica 88(2) (2020), 425–467, doi:10.3982/ECTA15925, Section 3.2, Theorem 5 with its proof and the remark after it (p. 444).
