# With three or more buyers the efficient auction profit is the only limit profit

In [the repeated auction game](repeated-auctions-without-commitment-to-future-reserve-prices.md), under Assumptions 1 and 2, if $n > 2$, or $n > 1$ and $f(0) = 0$, then the profit of the efficient auction is the unique limit equilibrium profit:

$$
\Pi^* = \Pi_* = \Pi^E.
$$

Moreover there are equilibria whose profits converge to $\Pi^E$ and whose reserve prices after time $0$ converge to $0$ as $\Delta \to 0$.

## Proof sketch

The maximal limit profit equals the value of the auxiliary problem. If a feasible trading-time function other than the efficient auction existed, an optimal solution would have to satisfy the payoff-floor constraint with equality at all late times, because $v(1 - F(v))$ is concave near $0$ under Assumption 2 and the optimum does not end with an atom; but with these numbers of buyers no trading-time path satisfies the binding constraint. So the auxiliary value is $\Pi^E$, [the zero-reserve bound](a-zero-reserve-price-secures-the-efficient-auction-profit.md) gives the matching lower bound, and stationary equilibria exist.

## Depends on

- [Repeated auctions without commitment to future reserve prices](repeated-auctions-without-commitment-to-future-reserve-prices.md)

## Proof depends on

- [Equilibria skim high valuations first](equilibria-skim-high-valuations-first.md)
- [A zero reserve price secures the efficient auction profit](a-zero-reserve-price-secures-the-efficient-auction-profit.md)

## Sources

- Qingmin Liu, Konrad Mierendorff, Xianwen Shi and Weijie Zhong, "Auctions with Limited Commitment", American Economic Review 109(3) (2019), 876–910, doi:10.1257/aer.20170882, Section III, Theorem 2 (p. 887), and Appendix E (p. 906), using Propositions 1–5 and Lemmas 5, 10–11.
