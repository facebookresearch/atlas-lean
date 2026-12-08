# Prices never fall to the lowest net value

In the durable-good game with an outside option, fix any perfect Bayesian equilibrium and any history $h$; let $\underline u(h)$ be the minimum of the support of the seller's belief about the buyer's net value $v - w$ at $h$, and $\underline p(h)$ the minimum of the support of the prices the seller charges at $h$. Then $\underline p(h) \ge \underline u(h)$: the seller never charges a price that leaves the lowest remaining net-value type a positive rent.

## Proof sketch

Suppose the largest rent $\Delta = \sup_h (\underline u(h) - \underline p(h))$ is positive and pick a history where the rent exceeds $(1-\epsilon)\Delta$ with $\epsilon < (1 - \delta)/2$. At any price up to $\underline p(h) + \epsilon\Delta$ every remaining type buys at once: buying beats leaving now and later, and by the choice of $\epsilon$ and the definition of $\Delta$ it also beats buying later. So the seller can raise its lowest price without losing the sale, a contradiction.

## Depends on

- [Durable-good sale to a buyer with an outside option](durable-good-sale-to-a-buyer-with-an-outside-option.md)

## Proof depends on

None.

## Sources

- Simon Board and Marek Pycia, "Outside Options and the Failure of the Coase Conjecture", American Economic Review 104(2) (2014), 656–671, doi:10.1257/aer.104.2.656 (author-hosted copy of the published article: http://www.econ.ucla.edu/sboard/papers/coase.pdf), Section I, Lemma 1 and its proof.
