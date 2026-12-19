# Success probability in finite slotted Aloha

Consider slotted Aloha with $m\ge 1$ nodes and no buffering (6a). Packet
arrivals at the nodes are independent Poisson processes of rate $\lambda/m$
each, with $\lambda\ge 0$. Each backlogged node retransmits on a fresh
Bernoulli trial of parameter $q_r$, with fixed $0<q_r\le 1$, independent of the
other trials and of the arrivals. Slots and arrivals follow the conventions of
the backlog transition page (arrivals start one slot before slot $0$): a node unbacklogged at the start
of a slot sends a new packet in it exactly when at least one packet arrived at
it during the preceding slot interval, and the backlogged set at the start of
the slot is independent of those arrivals and of the slot's retry trials. For
a slot starting with $n\in\{0,\ldots,m\}$ backlogged nodes, let $Q_a(i,n)$ and $Q_r(i,n)$ denote the
probabilities of $i$ first transmissions and of $i$ retransmissions,
respectively. These are the binomial masses for $(m-n,q_a)$ and $(n,q_r)$,
with $q_a=1-e^{-\lambda/m}$ and zero mass outside each support.

The probability $P_{\mathrm{succ}}(n)$ that the receiver gets a packet in
this slot is

$$P_{\mathrm{succ}}(n)=Q_a(1,n)Q_r(0,n)+Q_a(0,n)Q_r(1,n).$$

## Depends on

- [Idealized slotted multiaccess model](idealized-slotted-multiaccess-model.md)
- [Backlog transition matrix in finite slotted Aloha](finite-aloha-backlog-transitions.md)
- [Poisson process](../../../Probability/point-processes/poisson-processes/is-poisson-process.md)
- [Bernoulli random variable](../../../Probability/distributions/discrete/poisson-binomial-distribution/poisson-binomial-law/is-bernoulli-rv.md)
- [Independent random variables](../../../Probability/foundations/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Binomial law as a probability measure](../../../Probability/central-limit-theorems/poisson-limit-theorem/binomial-prob-measure.md)

## Proof depends on

- [Functions of disjoint blocks of independent random variables](../../../Probability/foundations/independent-events-and-random-variables/pi-systems-and-independence/independent-disjoint-blocks-functions.md)
- [Point probabilities of the Poisson law](../../../Probability/central-limit-theorems/poisson-limit-theorem/poisson-prob-measure-real-singleton.md)
- [Binomial distribution of a sum of i.i.d. Bernoulli variables](../../../Probability/distributions/discrete/poisson-binomial-distribution/poisson-binomial-law/bernoulli-sum-pmf-iid.md)

## Sources

- D. Bertsekas and R. Gallager, *Data Networks*, 2nd ed., Prentice Hall, 1992,
  [first author's copy of Chapter 4](https://web.mit.edu/dimitrib/www/Multiaccess_Data_Nets.pdf),
  §4.2.2, pp. 278–279, retry rule, (4.1)–(4.2) and the success cases before
  (4.3); p. 280, (4.5) for the probability.
